import Paper7.AlgebraCountFamily
import Paper7.DefinitionalCNF
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Nat.Size

/-! Actual width-three formulas with independently supplied unit clauses
on both sets of raw bits. All gate witnesses are forced, and every
selector branch has the exact claimed integer multiplicity. -/

namespace Paper7.CountCNF

open SharedCircuit BooleanExpressions DefinitionalCNF DistributedBit
open scoped BigOperators

def pinList (r P : ℕ) : List (Pin r P) :=
  [false,true] ×ˢ (List.finRange r ×ˢ List.finRange P)

theorem pinList_all {r P : ℕ} (a : Pin r P) : a∈pinList r P := by
  rcases a with ⟨b,i,k⟩; cases b <;> simp [pinList,List.mem_product]

theorem pinList_length (r P : ℕ) : (pinList r P).length=2*r*P := by
  simp [pinList,List.length_product,Nat.mul_assoc]
  omega

def pinCNF {I V : Type*} (coords : List I) (f : I→V) (values : I→Bool) : CNF V :=
  coords.map (fun i => [(f i,values i)])

theorem holds_pin {I V : Type*} (coords : List I) (f : I→V) (values : I→Bool) (a : V→Bool) :
    Holds (pinCNF coords f values) a ↔ ∀i∈coords,a (f i)=values i := by
  constructor
  · intro h i hi
    have hc := h _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
    cases hv : values i <;> simpa [clauseValue,literalValue,hv] using hc
  · intro h c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    have hh := h i hi
    cases hv : values i <;> simp [clauseValue,literalValue,hh,hv]

def pinnedFormula {I W : Type*} {n : ℕ} (p : Program (BoolGate (I⊕W)) n) (o : Fin n)
    (coords : List I) (vals : I→Bool) : CNF ((I⊕W)⊕Fin n) :=
  withOutput p o ++ pinCNF coords (fun i => .inl (.inl i)) vals

private theorem elim_full {I W : Type*} {n : ℕ} (a : (I⊕W)⊕Fin n→Bool) :
    Sum.elim (Sum.elim (fun i => a (.inl (.inl i))) (fun w => a (.inl (.inr w)))) (fun k => a (.inr k))=a := by
  funext p; rcases p with (i|w)|k <;> rfl

def pinnedEquiv {I W : Type*} {n : ℕ} (p : Program (BoolGate (I⊕W)) n) (o : Fin n)
    (coords : List I) (ha : ∀i,i∈coords) (vals : I→Bool) :
    {a // Holds (pinnedFormula p o coords vals) a} ≃
      {w : W→Bool // p.run (BoolGate.interpret (Sum.elim vals w)) o=true} := by
  let inputs (a : (I⊕W)⊕Fin n→Bool) := Sum.elim (fun i => a (.inl (.inl i))) (fun w => a (.inl (.inr w)))
  have hparts (a : (I⊕W)⊕Fin n→Bool) (h : Holds (pinnedFormula p o coords vals) a) :
      (∀i,a (.inl (.inl i))=vals i) ∧ (fun k => a (.inr k))=p.run (BoolGate.interpret (inputs a)) ∧
      p.run (BoolGate.interpret (inputs a)) o=true := by
    obtain ⟨hc,hp⟩ := (holds_append _ _ _).mp h
    have hgate := (output_characterization p o (inputs a) (fun k => a (.inr k))).mp (elim_full a ▸ hc)
    exact ⟨fun i => (holds_pin _ _ _ _).mp hp i (ha i),hgate⟩
  refine
    { toFun := fun a => ⟨fun w => a.1 (.inl (.inr w)),?_⟩
      invFun := fun w => ⟨Sum.elim (Sum.elim vals w.1) (p.run (BoolGate.interpret (Sum.elim vals w.1))),?_⟩
      left_inv := ?_
      right_inv := fun _ => rfl }
  · obtain ⟨hp,_,ho⟩ := hparts a.1 a.2
    change p.run (BoolGate.interpret (Sum.elim vals _)) o=true
    have hh : inputs a.val=Sum.elim vals (fun w => a.1 (.inl (.inr w))) := by
      funext v; cases v with
      | inl i => exact hp i
      | inr w => rfl
    exact (congrArg (fun x => p.run (BoolGate.interpret x) o) hh).symm.trans ho
  · rw [pinnedFormula,holds_append]
    refine ⟨(output_characterization _ _ _ _).mpr ⟨rfl,w.2⟩, (holds_pin _ _ _ _).mpr (fun _ _ => rfl)⟩
  · intro a
    obtain ⟨hp,hg,_⟩ := hparts a.1 a.2
    apply Subtype.ext
    have hh : inputs a.val=Sum.elim vals (fun w => a.1 (.inl (.inr w))) := by
      funext v; cases v with
      | inl i => exact hp i
      | inr w => rfl
    funext v; rcases v with (i|w)|k
    · exact (hp i).symm
    · rfl
    · exact (congrArg (fun x => p.run (BoolGate.interpret x) k) hh).symm.trans (congrFun hg k).symm

def buildFamily {r W P S : ℕ} (s : Fin r→ℕ) (hW : r≤2^W) : Built (Port r W P S) 0 :=
  build (formula s hW) .empty

def concrete {r W P S : ℕ} (s : Fin r→ℕ) (hW : r≤2^W) (u v : Words r P) :
    CNF (Port r W P S ⊕ Fin (buildFamily (P:=P) (S:=S) s hW).length) :=
  let F := buildFamily (P:=P) (S:=S) s hW
  pinnedFormula F.body F.output (pinList r P) (pins u v)

theorem pinned_count {r W P S : ℕ} (s : Fin r→ℕ) (hW : r≤2^W) (hs : ∀i,s i≤S) (u v : Words r P) :
    Nat.card {a // Holds (concrete (S:=S) s hW u v) a}=DistributedBit.count s u v := by
  let F := buildFamily (P:=P) (S:=S) s hW
  change Nat.card {a // Holds (pinnedFormula F.body F.output _ _) a}=_
  rw [Nat.card_congr (pinnedEquiv _ _ _ pinList_all _)]
  have he (w : Witness W P S→Bool) : F.body.run (BoolGate.interpret (Sum.elim (pins u v) w)) F.output=true ↔
      Accepted s u v (interpretation W P S w) := by
    dsimp only [F,buildFamily]
    rw [(build_correct (formula s hW) .empty (Sum.elim (pins u v) w)).2]
    exact formula_eval s hW u v w
  rw [Nat.card_congr ((interpretation W P S).subtypeEquiv he)]
  exact accepted_count s hW hs u v

theorem family_size {r W P S : ℕ} (s : Fin r→ℕ) (hW : r≤2^W) (u v : Words r P) :
    (buildFamily (P:=P) (S:=S) s hW).length ≤ 1+r*(50*P+4*W+4*S+14) ∧
    (concrete (S:=S) s hW u v).length ≤ 3*(1+r*(50*P+4*W+4*S+14))+1+2*r*P ∧
    (∀c∈concrete (S:=S) s hW u v,c.length≤3) ∧
    Nat.card (Port r W P S ⊕ Fin (buildFamily (P:=P) (S:=S) s hW).length) =
      2*r*P+W+2*P+S+(buildFamily (P:=P) (S:=S) s hW).length := by
  let F := buildFamily (P:=P) (S:=S) s hW
  have hn : F.length≤1+r*(50*P+4*W+4*S+14) :=
    (by simpa [F,buildFamily,build_length] using formula_cost (P:=P) (S:=S) s hW)
  have hm := output_size F.body F.output
  refine ⟨hn,?_,?_,?_⟩
  · change ((withOutput F.body F.output)++_).length≤_
    simp only [List.length_append,pinCNF,List.length_map,pinList_length]
    omega
  · intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · exact hm.2 c hc
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc; simp
  · simp [Port,Pin,Witness,Nat.card_eq_fintype_card]; ring

theorem succinct_family {r P : ℕ} (s : Fin r→ℕ) (hs : ∀i,s i<P) (u v : Words r P) :
    Nat.card {a // Holds (concrete (W:=r.size) (S:=P) s (Nat.lt_size_self r).le u v) a}=DistributedBit.count s u v ∧
    (concrete (W:=r.size) (S:=P) s (Nat.lt_size_self r).le u v).length≤
      3*(1+r*(54*P+4*r.size+14))+1+2*r*P := by
  refine ⟨pinned_count _ _ (fun i => (hs i).le) _ _,?_⟩
  have h := (family_size (W:=r.size) (S:=P) s (Nat.lt_size_self r).le u v).2.1
  convert h using 1; ring

#print axioms pinnedEquiv
#print axioms pinned_count
#print axioms family_size
#print axioms succinct_family

end Paper7.CountCNF
