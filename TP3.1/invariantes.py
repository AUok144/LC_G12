# Alínea 3: invariantes
# Apoio LLM: 
# implementação da verificação independente das condições de inicialização, preservação e segurança.



import z3
from sfots import declare, variaveis, init, trans, erro



# verifica a satisfabilidade de um conjunto de fórmulas
def verifica(*constraints):

    solver = z3.Solver()
    solver.set("timeout", 10000)
    solver.add(*constraints)

    return solver.check()


# substitui as variáveis de um estado pelas de outro
def substitui(formula, s, p):

    return z3.substitute(
        formula,
        *zip(variaveis(s), variaveis(p))
    )


# verifica se I é um invariante indutivo de segurança
def verifica_invariante(n, inv, T=trans):

    s = declare(0, n)
    p = declare(1, n)

    # Invariante no próximo estado
    inv_p = substitui(inv, s, p)

    return {
        "inicializacao": verifica(
            init(s), z3.Not(inv)
        ),

        "preservacao": verifica(
            inv, T(s, p), z3.Not(inv_p)
        ),

        "seguranca": verifica(
            inv, erro(s)
        )
    }