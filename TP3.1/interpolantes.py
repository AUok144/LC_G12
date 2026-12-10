# Alínea 3: interpolantes
# Apoio LLM: 
# esclarecimento do cálculo de interpolantes através de CHCs e sugestões de adaptação ao sistema proposicional;
# sugestões para a aplicação do algoritmo ao SFOTS, extração do invariante e recolha das métricas de desempenho.



import z3
from z3.z3util import get_vars
from sfots import declare, variaveis, init, trans, erro
from invariantes import verifica, substitui



class VerificacaoInconclusiva(Exception):
    pass


# verifica se dois estados são iguais
def iguais(s, p):

    return z3.And([
        a == b
        for a, b in zip(variaveis(s), variaveis(p))
    ])


# verifica se uma fórmula é insatisfazível
def unsat(*formulas):

    resultado = verifica(*formulas)

    if resultado == z3.unknown:
        raise VerificacaoInconclusiva(
            "O solver não conseguiu concluir"
        )

    return resultado == z3.unsat



# CÁLCULO DO INTERPOLANTE

# calcula um interpolante através de CHCs
def itp_spacer(A, B):

    va = get_vars(A)
    vb = get_vars(B)

    comuns = sorted(set(va) & set(vb), key=str)

    # elimina as variáveis exclusivas de A e B
    privadas_a = [v for v in va if v not in comuns]
    privadas_b = [v for v in vb if v not in comuns]

    if privadas_a:
        A = z3.Exists(privadas_a, A)
        A = z3.Tactic("qe")(A).as_expr()

    if privadas_b:
        B = z3.Exists(privadas_b, B)
        B = z3.Tactic("qe")(B).as_expr()

    A = z3.simplify(A)
    B = z3.simplify(B)

    # predicado desconhecido
    Itp = z3.Function(
        "Itp",
        *[v.sort() for v in comuns],
        z3.BoolSort()
    )

    C = Itp(*comuns)

    solver = z3.SolverFor("HORN")
    solver.set("timeout", 10000)

    # CHCs
    chc1 = z3.Implies(A, C)
    chc2 = z3.Implies(z3.And(C, B), False)

    solver.add(
        z3.ForAll(comuns, chc1) if comuns else chc1
    )

    solver.add(
        z3.ForAll(comuns, chc2) if comuns else chc2
    )

    resultado = solver.check()

    if resultado != z3.sat:
        raise VerificacaoInconclusiva(
            "Não foi possível calcular o interpolante"
        )

    inv = solver.model().eval(
        C, model_completion=False
    )

    inv = z3.Tactic("qe")(inv).as_expr()
    inv = z3.simplify(inv)

    if (
        verifica(A, z3.Not(inv)) != z3.unsat
        or verifica(inv, B) != z3.unsat
        or not set(get_vars(inv)).issubset(set(comuns))
    ):
        raise VerificacaoInconclusiva(
            "Interpolante inválido"
        )

    return inv



# ROTINA DO MAJORANTE

# procura um majorante que seja invariante
def majorante(C, Um, s, Xn, Ym, T,
              interpolante, max_maj):

    S = C

    for k in range(max_maj):

        # escreve S nas variáveis do estado Xn
        Sn = substitui(S, s, Xn)

        # sucessores dos estados que satisfazem S
        A = z3.And(
            Sn,
            T(Xn, Ym)
        )

        # verifica se existe interseção com Um
        if not unsat(A, Um):
            return None

        # calcula um novo interpolante
        Cs = interpolante(A, Um)

        # escreve o interpolante nas variáveis base
        Cs = substitui(Cs, Ym, s)

        # verifica se Cs implica S
        if unsat(Cs, z3.Not(S)):
            return S

        # expande o majorante
        S = z3.Tactic("ctx-solver-simplify")(z3.Or(S, Cs)).as_expr()

    # limite de iterações atingido
    return None



# ALGORITMO DE INTERPOLANTES E INVARIANTES

def model_check(N, interpolante=itp_spacer,
                estrategia="alternada",
                max_iter=30, max_maj=20,
                T=trans):

    if N < 1 or max_iter < 1 or max_maj < 1:
        raise ValueError("Parâmetros inválidos")

    if estrategia not in ("alternada", "só n", "só m"):
        raise ValueError("Estratégia desconhecida")

    # variáveis base
    s = declare(0, N)

    # estados dos traços R e U
    def X(i):
        return declare(f"X{i}", N)

    def Y(i):
        return declare(f"Y{i}", N)

    registo = []


    # PASSO 1: inicialização

    n = 0
    m = 0

    Rn = init(X(0))
    Um = erro(Y(0))


    try:

        for it in range(max_iter):


            # PASSO 2: verificar se existe um traço de erro

            A = z3.And(
                Rn,
                iguais(X(n), Y(m))
            )

            intersecao = not unsat(A, Um)

            registo.append((
                n, m, "2",
                "sat" if intersecao else "unsat"
            ))

            if intersecao:
                return "unsafe", (n, m), registo


            # PASSO 3: calcular um interpolante C

            C = interpolante(A, Um)

            # escreve C nas variáveis base
            C = substitui(C, Y(m), s)

            registo.append((n, m, "3", str(C)))


            # PASSO 4: verificar se C é invariante

            Cn = substitui(C, s, X(n))
            Cp = substitui(C, s, X(n+1))

            indutivo = unsat(
                Cn,
                T(X(n), X(n+1)),
                z3.Not(Cp)
            )

            if indutivo:

                registo.append((
                    n, m, "4", "C é invariante"
                ))

                return "safe", (C, n, m), registo

            registo.append((
                n, m, "4", "C não é invariante"
            ))


            # PASSO 5: procurar um majorante invariante

            S = majorante(
                C, Um, s, X(n), Y(m),
                T, interpolante, max_maj
            )

            if S is not None:

                registo.append((
                    n, m, "5", "Majorante invariante"
                ))

                return "safe", (S, n, m), registo

            registo.append((
                n, m, "5", "Majorante não encontrado"
            ))


            # PASSO 6: aumentar n ou m

            if (
                estrategia == "só n"
                or (
                    estrategia == "alternada"
                    and it % 2 == 0
                )
            ):

                Rn = z3.And(
                    Rn,
                    T(X(n), X(n+1))
                )

                n += 1

            else:

                Um = z3.And(
                    Um,
                    T(Y(m+1), Y(m))
                )

                m += 1


    except VerificacaoInconclusiva as e:

        registo.append((n, m, "?", str(e)))

        return "unknown", (n, m), registo


    # limite de iterações atingido
    return "unknown", (n, m), registo



# VERIFICAÇÃO COM INTERPOLANTES

def verifica_interpolantes(n, variante=False):

    resultado, certificado, registo = model_check(
        N=n,
        interpolante=itp_spacer,
        estrategia="alternada",
        max_iter=10,
        max_maj=5,
        T=lambda s, p: trans(s, p, variante)
    )

    # extração e validação do invariante
    inv = None

    if resultado == "safe":

        validacao = verifica_certificado(
            n,
            certificado,
            T=lambda s, p: trans(s, p, variante)
        )

        if all(v == z3.unsat for v in validacao.values()):

            inv = certificado[0]

        else:

            registo.append((
                certificado[1],
                certificado[2],
                "?",
                "Certificado inválido"
            ))

            resultado = "unknown"
            certificado = None

    # número de iterações do ciclo principal
    iteracoes = sum(
        passo == "2"
        for _, _, passo, _ in registo
    )

    return {
        "resultado": resultado,
        "iteracoes": iteracoes,
        "invariante": inv,
        "certificado": certificado,
        "registo": registo
    }



# VERIFICAÇÃO INDEPENDENTE DO CERTIFICADO

def verifica_certificado(N, certificado, T=trans):

    S, n, m = certificado

    s = declare(0, N)
    p = declare(1, N)

    def X(i):
        return declare(f"VX{i}", N)

    def Y(i):
        return declare(f"VY{i}", N)


    # reconstrução de Rn
    Rn = init(X(0))

    for i in range(n):

        Rn = z3.And(
            Rn,
            T(X(i), X(i+1))
        )


    # reconstrução de Um
    Um = erro(Y(0))

    for i in range(m):

        Um = z3.And(
            Um,
            T(Y(i+1), Y(i))
        )


    # 1. preservação do invariante
    preservacao = verifica(
        S,
        T(s, p),
        z3.Not(substitui(S, s, p))
    )


    # 2. Rn implica S
    implica = verifica(
        Rn,
        z3.Not(substitui(S, s, X(n)))
    )


    # 3. S e Um são incompatíveis
    disjunto = verifica(
        Um,
        substitui(S, s, Y(m))
    )


    # 4. ausência de erros nos traços mais curtos
    curtos = []

    for k in range(n+m):

        Rk = init(X(0))

        for i in range(k):

            Rk = z3.And(
                Rk,
                T(X(i), X(i+1))
            )

        curtos.append(
            verifica(Rk, erro(X(k)))
        )


    if z3.sat in curtos:
        tracos_curtos = z3.sat

    elif z3.unknown in curtos:
        tracos_curtos = z3.unknown

    else:
        tracos_curtos = z3.unsat


    return {
        "preservacao": preservacao,
        "Rn_implica_S": implica,
        "S_disjunto_Um": disjunto,
        "tracos_curtos": tracos_curtos
    }

