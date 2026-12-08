# Alínea 5: comparação do desempenho dos algoritmos
# Apoio LLM: 
# sugestão e implementação da medida da dimensão do invariante através da contagem dos nós da árvore sintática;
# sugestão da uniformização dos resultados dos algoritmos;
# esclarecimento da representação do SFOTS através de CHCs e orientação para a aplicação direta do Spacer;
# sugestões para a recolha e comparação das métricas de desempenho dos três algoritmos.



import z3
import time
from sfots import declare, variaveis, init, trans, erro
from pdr_anel import verifica_pdr
from interpolantes import verifica_interpolantes



# função auxiliar para calcular a dimensão dos invariantes
def dimensao_invariante(inv):

    if inv is None:
        return None

    return 1 + sum(
        dimensao_invariante(filho)
        for filho in inv.children()
    )


# função auxiliar para uniformizar os resultados
def cria_resultado(resultado, tempo, iteracoes, inv):

    if inv is not None:
        inv = z3.simplify(inv)

    return {
        "resultado": resultado,
        "tempo": tempo,
        "iteracoes": iteracoes,
        "invariante": inv,
        "dimensao": dimensao_invariante(inv)
    }


# verificação da segurança com Spacer
def verifica_spacer(n, variante=False):

    if n < 1:
        raise ValueError("n deve ser positivo")

    # declaração dos estados
    s = declare(0, n)
    p = declare(1, n)

    xs = variaveis(s)
    xp = variaveis(p)

    # predicado dos estados acessíveis
    R = z3.Function(
        "R",
        *[v.sort() for v in xs],
        z3.BoolSort()
    )

    solver = z3.SolverFor("HORN")
    solver.set("timeout", 10000)

    # CHC 1: inicialização
    solver.add(
        z3.ForAll(
            xs,
            z3.Implies(init(s), R(*xs))
        )
    )

    # CHC 2: relação de transição
    solver.add(
        z3.ForAll(
            xs + xp,
            z3.Implies(
                z3.And(
                    R(*xs),
                    trans(s, p, variante)
                ),
                R(*xp)
            )
        )
    )

    # CHC 3: segurança
    solver.add(
        z3.ForAll(
            xs,
            z3.Implies(
                z3.And(R(*xs), erro(s)),
                z3.BoolVal(False)
            )
        )
    )

    # verificação
    resultado = solver.check()

    # estatísticas do Spacer
    estatisticas = {
        nome.replace("-", " ").lower(): valor
        for nome, valor in solver.statistics()
    }

    iteracoes = estatisticas.get("spacer num queries")

    # extração do invariante
    inv = None

    if resultado == z3.sat:

        modelo = solver.model()
        inv = modelo.eval(R(*xs))

    # uniformização dos estados
    if resultado == z3.sat:
        estado = "safe"

    elif resultado == z3.unsat:
        estado = "unsafe"

    else:
        estado = "unknown"

    return {
        "resultado": estado,
        "iteracoes": iteracoes,
        "invariante": inv,
        "estatisticas": estatisticas
    }


# executa um algoritmo e mede o tempo de execução
def executa_algoritmo(algoritmo, n):

    inicio = time.perf_counter()

    r = algoritmo(n, variante=False)

    fim = time.perf_counter()

    tempo = fim - inicio

    return cria_resultado(
        r["resultado"],
        tempo,
        r["iteracoes"],
        r["invariante"]
    )


# apresenta os resultados numa tabela
def apresenta_resultados(resultados):

    print(
        f"{'N':<5}"
        f"{'Algoritmo':<18}"
        f"{'Resultado':<12}"
        f"{'Tempo (s)':<15}"
        f"{'Iterações*':<15}"
        f"{'Dimensão':<10}"
    )

    print("-" * 75)

    for r in resultados:

        iteracoes = (
            r["iteracoes"]
            if r["iteracoes"] is not None
            else "N/D"
        )

        dimensao = (
            r["dimensao"]
            if r["dimensao"] is not None
            else "N/D"
        )

        print(
            f"{r['N']:<5}"
            f"{r['algoritmo']:<18}"
            f"{r['resultado']:<12}"
            f"{r['tempo']:<15.6f}"
            f"{str(iteracoes):<15}"
            f"{str(dimensao):<10}"
        )

    print("\n* Métricas de iteração distintas:")
    print("PDR: frames")
    print("Interpolantes: iterações do ciclo principal")
    print("Spacer: consultas internas")


# compara os algoritmos para diferentes valores de N
def comparacao(valores_n):

    resultados = []

    algoritmos = {
        "PDR": verifica_pdr,
        "Interpolantes": verifica_interpolantes,
        "Spacer": verifica_spacer
    }

    for n in valores_n:

        for nome, algoritmo in algoritmos.items():

            r = executa_algoritmo(algoritmo, n)

            resultados.append({
                "N": n,
                "algoritmo": nome,
                **r
            })

    return resultados







