
default:
	lake build

dependencies.svg: dependencies.dot
	dot -Tsvg dependencies.dot > $@

FOLDER = EpistemicSabotage

LEAN_FILES := $(wildcard $(FOLDER)/*.lean)

dependencies.dot: $(LEAN_FILES)
	@echo "digraph {" > $@
	@$(foreach file, $^ ,\
					if grep -q "sorry" "$(file)"; then \
									echo "$(basename $(notdir $(file))) [ label = \"$(basename $(notdir $(file)))?\", color="red", href = \"$(BASE)$(basename $(notdir $(file))).html\" ]" >> $@; \
					else \
									echo "$(basename $(notdir $(file))) [ label = \"$(basename $(notdir $(file)))✓\", color="green", href = \"$(BASE)$(basename $(notdir $(file))).html\" ]" >> $@; \
					fi;)
	@(grep -nr "import $(FOLDER)" $(FOLDER)/*.lean | awk -F '[./]' '{print $$4 " -> " $$2}') >> $@
	@echo "}" >> $@
