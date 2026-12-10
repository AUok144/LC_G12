# Alínea 2: verificação com k-indução
# Apoio LLM: 
# implementação da condição de distinção entre estados para garantir a utilização de traços simples;
# revisão da adaptação da k-indução do TP2,esclarecimento do passo indutivo e inclusão de traços simples;
# implementação da identificação da transição realizada entre dois estados consecutivos;
# implementação da apresentação dos contraexemplos e posterior adaptação à variante insegura.



import z3
from sfots import declare, variaveis, init, transicoes, trans, erro, seguranca



# verifica se dois estados são diferentes
def diferentes(s, p):

    return z3.Or([
        a != b
        for a, b in zip(variaveis(s), variaveis(p))
    ])


# verificação através de k-indução (com traços simples)
def kinduction(n, k, simples=True):

    if n < 1 or k < 1:
        raise ValueError("n e k devem ser positivos")



    # CASO BASE
    
    for j in range(k):

        solver = z3.Solver()

        # cria j+1 estados: s0, s1, ..., sj
        states = [declare(i, n) for i in range(j+1)]

        # condições do estado inicial
        solver.add(init(states[0]))

        # transições entre os estados
        for i in range(j):
            solver.add(trans(states[i], states[i+1]))

        # procura um estado que viole a propriedade de segurança
        solver.add(erro(states[j]))

        base = solver.check()

        if base != z3.unsat:
            return {
                "base": base,
                "passo": None,
                "states": states,
                "modelo": solver.model() if base == z3.sat else None
            }



    # PASSO INDUTIVO
    
    solver = z3.Solver()

    # cria k+1 estados
    states = [declare(i, n) for i in range(k+1)]

    # transições entre os estados
    for i in range(k):
        solver.add(trans(states[i], states[i+1]))

    # assume a segurança nos primeiros k estados
    for i in range(k):
        solver.add(seguranca(states[i]))

    # garante que o traço é simples
    if simples:
        for i in range(k+1):
            for j in range(i+1, k+1):
                solver.add(diferentes(states[i], states[j]))

    # procura uma violação no estado seguinte
    solver.add(erro(states[k]))

    passo = solver.check()

        

    # RESULTADOS
    return {
        "base": base,
        "passo": passo,
        "states": states,
        "modelo": solver.model() if passo == z3.sat else None
    }



# ENCONTRAR UM CONTRAEXEMPLO

def identifica_transicao(s, p, modelo, variante=False):

    for nome, formula in transicoes(s, p, variante):

        if z3.is_true(modelo.eval(formula)):
            return nome

    return "Transição desconhecida"


def apresenta_traco(resultado, variante=False):

    modelo = resultado["modelo"]
    states = resultado["states"]

    if modelo is None:
        print("Não existe contraexemplo disponível.")
        return

    n = len(states[0]["w"])

    for k, s in enumerate(states):

        if k > 0:

            acao = identifica_transicao(
                states[k-1], s, modelo, variante
            )

            print(f"\n--- {acao} --->")

        print(f"\nEstado {k}:")

        for i in range(n):

            w = modelo.eval(s["w"][i])
            c = modelo.eval(s["c"][i])
            t = modelo.eval(s["t"][i])

            print(f"P{i}: w={w}, c={c}, t={t}")

        print("Seguro:", modelo.eval(seguranca(s)))

