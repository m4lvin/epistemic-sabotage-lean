import os
import json
import matplotlib.pyplot as plt

def make_plot(g_data:list['float'], h_data:list['float'], file_name, plt_title):
  plt.rcParams.update({
    "text.usetex": True,
    "text.latex.preamble": r"\usepackage{amssymb}"  # Required for \lozenge and \blacksquare
  })
  plt.clf()
  plt.plot(g_data,color = 'red', linestyle='dashed', label="G Model Checking")
  plt.plot(h_data, color = 'blue', linestyle='-.', label = "H Model Checking")
  plt.legend()
  plt.grid(True, linestyle=':', alpha=0.3)
  plt.xlabel('Formula depth')
  plt.ylabel('Execution time')
  try:
    plt.title(plt_title[0])
  except Exception as e:
    print(f"There has been an error: {e}")
    print("Reverting to plain text")
    plt.title(plt_title[1])

  # plt.savefig(file_name, dpi=400, bbox_inches='tight')
  # print(f"Done creating {file_name}")

  plt.show()

def main(json_path, plt_title:tuple[str]):
  data = {}
  with open(json_path, 'r') as f:
    data = json.load(f)
  graph_data = data['benchmark-data']['graph']
  history_data = data['benchmark-data']['history']
  make_plot(graph_data, history_data, f"{json_path[:-5]}.png", plt_title)



if __name__ == "__main__":
  plot_titles= [(r"$K \blacksquare \lozenge^n \lozenge \top \rightarrow $", "K [D]<>^n <>T -> ")]
  for i in [0]:
    main(f"benchmark-data-bench-ex-{i+1}.json", plot_titles[i])
