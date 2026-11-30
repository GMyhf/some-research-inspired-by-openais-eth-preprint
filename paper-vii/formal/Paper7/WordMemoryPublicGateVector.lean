import Paper7.WordMultiTapeFlatBlock
import Paper7.WordMemorySortCircuit

/-! Concatenation and output addressing for genuinely shared vectors
of constant-size cells in the original gate-variable order. -/
namespace Paper7.WordSimulation.MultiTape.Flat
open Interpreter

theorem project_rows {I O P : Type} (c : Block I O) (f : P→O) (p : I→Sig) (b : ℕ):
    (lower (c.project f) p b).body=(lower c p b).body:=by simp [Block.project,lower]
theorem project_out {I O P : Type} (c : Block I O) (f : P→O) (p : I→Sig) (b : ℕ) (i : P):
    (lower (c.project f) p b).out i=(lower c p b).out (f i):=rfl

theorem vector_rows {I : Type} (n : ℕ) (f : Fin n→Block I Unit) (p : I→Sig) (b h : ℕ)
    (same : ∀i,(f i).gates=h):
    (lower (Block.vector n f) p b).body=
      (List.ofFn (fun i:Fin n=>(lower (f i) p (b+h*i.val)).body)).flatten ∧
      ∀i:Fin n,(lower (Block.vector n f) p b).out i=(lower (f i) p (b+h*i.val)).out ():=by
  induction n generalizing b with
  | zero=>exact ⟨rfl,fun i=>i.elim0⟩
  | succ n ih=>
    have A:=ih (fun j=>f j.succ) (b+h) (fun j=>same j.succ)
    have shift (j : Fin n):b+h+h*j.val=b+h*j.succ.val:=by
      change b+h+h*j.val=b+h*(j.val+1);rw [Nat.mul_add,Nat.mul_one];omega
    constructor
    · rw [Block.vector,project_rows,List.ofFn_succ,List.flatten_cons]
      change (lower (f 0) p b).body++(lower (Block.vector n (fun j=>f j.succ)) p (b+(f 0).gates)).body=_
      rw [same,A.1];simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
      congr 1;congr 1;congr 1;funext j;rw [shift]
    · intro i;refine Fin.cases ?_ (fun j=>?_) i
      · simp [Block.vector,project_out,lower]
      · change (lower (Block.vector n (fun z=>f z.succ)) p (b+(f 0).gates)).out j=_
        rw [same,A.2,shift]

def muxList (b : ℕ) (c t e : Sig):List Row:=
  [binaryRow b (· && ·) c t,binaryRow (b+1) (fun a x=> !a && x) c e,
    binaryRow (b+2) (· || ·) ⟨b,false⟩ ⟨b+1,false⟩]

theorem mux_list {I : Type} (c t e : I) (p : I→Sig) (b : ℕ):
    (lower (Block.mux c t e) p b).body=muxList b (p c) (p t) (p e) ∧
    (lower (Block.mux c t e) p b).out ()=⟨b+2,false⟩:=⟨rfl,rfl⟩

theorem mux_vector {I : Type} (n : ℕ) (c : I) (t e : Fin n→I) (p : I→Sig) (b : ℕ):
    (lower (Block.muxVector c t e) p b).body=
      (List.ofFn (fun i:Fin n=>muxList (b+3*i.val) (p c) (p (t i)) (p (e i)))).flatten ∧
    ∀i:Fin n,(lower (Block.muxVector c t e) p b).out i=⟨b+3*i.val+2,false⟩:=by
  have A:=vector_rows n (fun i=>Block.mux c (t i) (e i)) p b 3 (fun _=>rfl)
  exact ⟨A.1,fun i=>A.2 i⟩

end Paper7.WordSimulation.MultiTape.Flat
#print axioms Paper7.WordSimulation.MultiTape.Flat.mux_vector
