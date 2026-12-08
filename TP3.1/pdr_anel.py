# Alínea 3: implementação de PDR
# Apoio LLM: 
# sugestões para a adaptação da implementação do docente ao SFOTS proposicional;
# apoio na aplicação do PDR, extração do invariante e recolha das métricas de desempenho.



import z3
from sfots import declare, variaveis, init, trans, erro



# IMPLEMENTAÇÃO FORNECIDA PELO DOCENTE
# Código adaptado da implementação pdr_lia.py disponibilizada pelo docente no repositório LC.


def mbp(model, elim, fml):
    n = len(elim)
    arr = (z3.z3types.Ast * n)(*[v.as_ast() for v in elim])
    r = z3.Z3_qe_model_project(fml.ctx_ref(), model.model, n, arr, fml.as_ast())
    return z3.ExprRef(r, fml.ctx)

def literais(f):
    f = z3.simplify(f)
    if z3.is_true(f):
        return []
    if z3.is_and(f):
        return [l for c in f.children() for l in literais(c)]
    if z3.is_eq(f) and z3.is_int(f.arg(0)):
        return [f.arg(0) <= f.arg(1), f.arg(0) >= f.arg(1)]
    return [f]

def conj(cubo):
    return z3.And(cubo) 


class CFA:
    def __init__(self, nomes, ramos, programa, init="system", error="error"):
        self.nomes = nomes

        # alteração para variáveis booleanas para conseguir trabalhar com SFOTS
        self.X = [z3.Bool(n) for n in nomes]
        self.Xp = [z3.Bool(n + "'") for n in nomes]
        
        self.init, self.error = init, error
        self.ramos = ramos
        self.programa = programa
        self.locais = sorted({l for e in ramos for l in e},key=lambda l: (l != init, l == error))

    def linha(self, f): # f(X) -> f(X')
        return z3.substitute(f, *zip(self.X, self.Xp))

    def entradas(self, l): # ramos que chegam a l
        return [(a, t) for (a, b), t in self.ramos.items() if b == l]


class Limite(Exception):
        pass


class PDR:
    def __init__(self, S, generalizar=True, usar_mbp=True, max_N=10, max_passos=300):
        self.S, self.generalizar, self.usar_mbp = S, generalizar, usar_mbp
        self.max_N, self.max_passos = max_N, max_passos
        self.lemas = {l: [] for l in S.locais}    # local -> [[cubo, nível]] ; lema = ¬cubo
        self.N, self.passos, self.log = 0, 0, []

    def nota(self, acao, local, formula):
        self.log.append({"N": self.N, "ação": acao, "local": local, "fórmula": formula})

    def F(self, i, l):
        if l == self.S.init:
            return z3.BoolVal(True)
        if i == 0:
            return z3.BoolVal(False)
        return z3.And([z3.Not(conj(c)) for c, k in self.lemas[l] if k >= i])

    def tem_predecessor(self, cubo, l, i):
        for a, tau in self.S.entradas(l):
            s = z3.Solver()
            s.add(self.F(i - 1, a), tau, self.S.linha(conj(cubo)))
            if s.check() == z3.sat:
                return a, tau, s.model()
        return None

    def predecessor(self, tau, cubo, m):
        S = self.S
        if self.usar_mbp:      # cubo de (des)igualdades lineares: cobre infinitos estados
            return literais(mbp(m, S.Xp, z3.And(tau, S.linha(conj(cubo)))))
        return [v == m.eval(v, model_completion=True) for v in S.X]   # um só estado

    def generaliza(self, cubo, l, i):
        if not self.generalizar:
            return cubo
        cubo = list(cubo)
        for lit in list(cubo):
            menor = [k for k in cubo if not k.eq(lit)]
            if self.tem_predecessor(menor, l, i) is None:
                cubo = menor
        return cubo

    def novo_lema(self, cubo, l, nivel):
        for lem in self.lemas[l]:
            if len(lem[0]) == len(cubo) and all(a.eq(b) for a, b in zip(lem[0], cubo)):
                lem[1] = max(lem[1], nivel)
                return
        self.lemas[l].append([cubo, nivel])

    def bloqueia(self, cubo, l, i):
        S = self.S
        pilha = [(cubo, l, i, None)]
        while pilha:
            self.passos += 1
            if self.passos > self.max_passos:
                raise Limite
            ob = pilha[-1]
            cubo, l, i, _ = ob
            if l == S.init:                       # P_system = True: é um estado inicial
                caminho = []
                while ob:
                    caminho.append(ob[1])
                    ob = ob[3]
                self.nota("contra-exemplo", "", " → ".join(caminho))
                return caminho
            r = self.tem_predecessor(cubo, l, i)
            if r is None:
                g = self.generaliza(cubo, l, i)
                j = i                             # empurra o lema o mais longe possível
                while j < self.N and self.tem_predecessor(g, l, j + 1) is None:
                    j += 1
                self.novo_lema(g, l, j)
                self.nota(f"lema em F_{j}", l, str(z3.simplify(z3.Not(conj(g)))))
                pilha.pop()
            else:
                a, tau, m = r
                p = self.predecessor(tau, cubo, m)
                self.nota(f"obrigação de nível {i - 1}", a, str(conj(p)))
                pilha.append((p, a, i - 1, ob))
        return None

    def propaga(self):
        for i in range(1, self.N + 1):
            for l in self.S.locais:
                for lem in self.lemas[l]:
                    if lem[1] == i and self.tem_predecessor(lem[0], l, i + 1) is None:
                        lem[1] = i + 1
            if all(k != i for l in self.S.locais for _, k in self.lemas[l]):
                return i
        return None

    def resolve(self):
        S = self.S
        try:
            while self.N < self.max_N:
                self.N += 1
                self.nota("novo frame", "", f"N = {self.N}")
                cex = self.bloqueia([], S.error, self.N)
                if cex:
                    return "unsat", cex
                i = self.propaga()
                if i is not None:
                    self.nota("ponto fixo", "", f"F_{i} = F_{i + 1}")
                    return "sat", {l: z3.simplify(self.F(i + 1, l)) for l in S.locais}
        except Limite:
            self.nota("limite de passos", "", f"{self.max_passos} obrigações tratadas")
        return "unknown", None



# consrui o CFA 
def cria_cfa(n, T=trans):

    s = declare(0, n)
    p = declare(1, n)

    xs = variaveis(s)
    xp = variaveis(p)

    nomes = [str(v) for v in xs]

    # variáveis seguintes utilizadas pela classe CFA
    xp_cfa = [z3.Bool(nome + "'") for nome in nomes]


    # adapta as variáveis seguintes ao formato do CFA
    def adapta(formula):
        return z3.substitute(formula, *zip(xp, xp_cfa))


    # permanência das variáveis
    iguais = z3.And([a == b for a, b in zip(xs, xp)])

    ramos = {
        ("system", "anel"): adapta(init(p)),
        ("anel", "anel"): adapta(T(s, p)),
        ("anel", "error"): adapta(z3.And(erro(s), iguais))
    }

    return CFA(nomes, ramos, "Exclusão mútua em anel")


# verifica a segurança com PDR
def verifica_pdr(n, variante=False):

    sistema = cria_cfa(
        n,
        T=lambda s, p: trans(s, p, variante)
    )

    pdr = PDR(
        sistema,
        generalizar=True,
        usar_mbp=False,
        max_N=20,
        max_passos=10000
    )

    resultado, testemunha = pdr.resolve()

    # extração do invariante
    inv = None

    if resultado == "sat":
        inv = testemunha["anel"]

    # uniformização dos estados
    estados = {
        "sat": "safe",
        "unsat": "unsafe",
        "unknown": "unknown"
    }

    return {
        "resultado": estados[resultado],
        "iteracoes": pdr.N,
        "invariante": inv,
        "passos": pdr.passos,
        "certificado": testemunha
    }

