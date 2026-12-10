# Alínea 1: construção do SFOTS
# Apoio LLM: 
# esclarecimento da atualização e permanência das variáveis;
# esclarecimento das guardas e atualizações das transições e revisão das funções desenvolvidas;
# sugestão da construção da relação de transição através da disjunção das transições individuais;
# implementação da transição de regeneração do testemunho;
# revisão da função e sugestão da adaptação à variante insegura.



import z3



# declara as variáveis de um estado
def declare(k, n):

    return {
        "w": [z3.Bool(f"w_{i}_{k}") for i in range(n)],
        "c": [z3.Bool(f"c_{i}_{k}") for i in range(n)],
        "t": [z3.Bool(f"t_{i}_{k}") for i in range(n)]
    }


# lista de todas as variáveis de um estado
def variaveis(s):

    return s["w"] + s["c"] + s["t"]


# declara o estado inicial
def init(s):

    n = len(s["w"])
    constraints = []

    for i in range(n):

        # todos inativos
        constraints.append(z3.Not(s["w"][i]))
        constraints.append(z3.Not(s["c"][i]))

        # p0 inicia com posse do testemunho
        constraints.append(s["t"][i] == (i == 0))

    return z3.And(constraints)


# atualiza as variáveis pretendidas
def atualiza(s, p, alteracoes):

    constraints = []
    n = len(s["w"])

    for v in ["w", "c", "t"]:
        for i in range(n):

            if (v, i) in alteracoes:
                constraints.append(
                    p[v][i] == alteracoes[(v, i)]
                )
            else:
                constraints.append(
                    p[v][i] == s[v][i]
                )

    return z3.And(constraints)


# identifica um processo inativo
def inativo(s, i):

    return z3.And(
        z3.Not(s["w"][i]),
        z3.Not(s["c"][i])
    )


# transição: pedir
def pedir(s, p, i):

    return z3.And(
        inativo(s, i),
        atualiza(s, p, {
            ("w", i): True
        })
    )


# transição: entrar
def entrar(s, p, i):

    return z3.And(
        s["w"][i],
        s["t"][i],
        atualiza(s, p, {
            ("w", i): False,
            ("c", i): True
        })
    )


# transição: sair
def sair(s, p, i):

    n = len(s["w"])
    j = (i + 1) % n

    return z3.And(
        s["c"][i],
        atualiza(s, p, {
            ("w", i): False,
            ("c", i): False,
            ("t", i): False,
            ("t", j): True
        })
    )


# transição: passar
def passar(s, p, i):

    n = len(s["w"])
    j = (i + 1) % n

    return z3.And(
        inativo(s, i),
        s["t"][i],
        atualiza(s, p, {
            ("t", i): False,
            ("t", j): True
        })
    )


# apresenta os traços de execução
# para facilitar a verificação foi adicionada um parâmetro booleano
def transicoes(s,p,variante=False):
    n = len(s["w"])
    r = []
    
    for i in range(n):

        r.append((f"pedir({i})", pedir(s, p, i)))
        r.append((f"entrar({i})", entrar(s, p, i)))
        r.append((f"sair({i})", sair(s, p, i)))
        r.append((f"passar({i})", passar(s, p, i)))

        if variante:
            r.append((f"regenerar({i})", regenerar(s, p, i)))
    
    return r


# define a relação de transição
def trans(s, p, variante=False):

     return z3.Or([
        formula for nome, formula in transicoes(s, p, variante)
    ])


# define a condição de erro
def erro(s):

    n = len(s["c"])

    return z3.Or([
        z3.And(s["c"][i], s["c"][j])
        for i in range(n)
        for j in range(i + 1, n)
    ])


# propriedade de segurança
def seguranca(s):

    return z3.Not(erro(s))



# FUNÇÕES AUXILIARES PARA O BMC

def regenerar(s, p, i):

    return z3.And(
        s["w"][i],
        z3.Not(s["t"][i]),
        atualiza(s, p, {
            ("t", i): True
        })
    )


# define a relação de transição da variante insegura
def trans_insegura(s, p):

    return trans(s, p, variante=True)