import PEqualNP.Defs

/- A counterexample to L-meta-98157 as posted. All eight gates are AND/OR. -/
namespace PEqualNP.Outside.L_meta_98157_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def C : Circuit :=
  ⟨[⟨.and,[0,3]⟩,⟨.and,[0,5]⟩,⟨.or,[1,6]⟩,⟨.and,[2,8]⟩,
    ⟨.or,[7,9]⟩,⟨.and,[4,8]⟩,⟨.and,[3,11]⟩,⟨.or,[10,12]⟩],13⟩
def bank : Set Nat := {w | w≤10 ∧ w≠4}
theorem mono : Monotone2 C := by simp [C,Monotone2]
theorem ancestors : ∃ S : Set Nat, 10 ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 4) ∧
    (6 ≤ w → ∀ g ∈ C.gates[w-6]?, ∀ i ∈ g.inputs, i < w → i ∈ S) := by
  refine ⟨bank,by simp [bank],?_⟩
  intro w hw
  change w≤10 ∧ w≠4 at hw
  refine ⟨fun _=>hw.2,?_⟩
  intro h g hg i hi _
  have le := hw.1
  interval_cases w <;> simp [C] at hg <;> subst g <;> simp at hi <;>
    rcases hi with rfl|rfl <;> simp [bank]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Local98157Counterexample :
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 17215830820326006976 (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧ o < 6 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 4) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = Nat.testBit 17215830820326006976 (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 4 then 2 ^ j.val else 0)) :=
  ⟨PEqualNP.Outside.L_meta_98157_aux.C,10,PEqualNP.Outside.L_meta_98157_aux.mono,by decide,by decide +kernel,
    by decide,PEqualNP.Outside.L_meta_98157_aux.ancestors,by decide +kernel⟩

end PEqualNP.Outside.L_meta_98157_aux

theorem PEqualNP.Outside.L_meta_98157 :
  ¬ (¬ (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 17215830820326006976 (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧ o < 6 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 4) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = Nat.testBit 17215830820326006976 (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 4 then 2 ^ j.val else 0)))) :=
  fun h => h PEqualNP.Outside.L_meta_98157_aux.Local98157Counterexample

