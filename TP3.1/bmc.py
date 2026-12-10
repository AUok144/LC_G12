# Alínea 4: variante insegura e BMC
# Apoio LLM: orientação para a implementação do BMC a partir do caso base da k-indução e revisão da função desenvolvida.



import z3
from sfots import declare, init, trans, erro



def bmc(n, limite, variante=False):

    if n < 1 or limite < 0:
        raise ValueError("Parâmetros inválidos")

    for k in range(limite + 1):

        solver = z3.Solver()

        # cria k+1 estados
        states = [declare(i, n) for i in range(k+1)]

        # cria o estado inicial
        solver.add(init(states[0]))

        # adiciona as k transições
        for i in range(k):
            solver.add(trans(states[i], states[i+1], variante))

        # procura um erro no último estado
        solver.add(erro(states[k]))

        # verifica o resultado do solver
        resultado = solver.check()

        # se sat, devolve o contraexemplo
        if resultado == z3.sat:

            return {
                "resultado": resultado,
                "k": k,
                "states": states,
                "modelo": solver.model()
            }

        # se unknown, trata como inconclusivo
        if resultado == z3.unknown:

            return {
                "resultado": resultado,
                "k": k,
                "states": states,
                "modelo": None
            }

        # se unsat, continuar a procura


    # não foi encontrado um erro até ao limite
    return {
        "resultado": z3.unsat,
        "k": limite,
        "states": [],
        "modelo": None
    }

