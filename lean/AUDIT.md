# Kernel axiom audit

Lean reported dependencies for 25 distinct declarations in 25 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 11.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `PassiveMemory.lemma_2_3_bandwidth` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_2_3_commutator` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_2_3_commutator_ref` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_3_1` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_3_2` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_3_2_qubits` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_3_2_reference` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_4_2_observable` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_5_1_a` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_5_1_b` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_5_1_c` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.prop_2_1_counts` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.prop_2_1_sound` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.prop_2_1_sound_rate` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.prop_4_1` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_2_2_decoded_obs` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_2_2_decoded_obs_ref` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_2_2_reps_exist` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_1_abstract` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_1_n0` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_1_qubits` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_1_qubits_ref` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_2_c_abstract` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_2_c_qubits` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_2_c_qubits_ref` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
