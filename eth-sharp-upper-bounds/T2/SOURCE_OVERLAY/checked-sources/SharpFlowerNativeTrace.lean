import SharpFlowerNativeEvents

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
open Paper7 Paper7.MainSparse Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Routines
open ETHSharpOuter.SparseDfs
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
variable {k n : ℕ}

abbrev LogicalState (n k : ℕ) := List (RuntimeNode (Fin n) n k) × ℕ

/-- The leaf gets the precise capped-and-clean formula represented by
its actual bitmap and uses the exact count at the requested width.
The branch event does not invoke D. -/
def CertifiedEvent (n k : ℕ) (header : Paper7.NativeDfsControl.Files.Word) (cost : Form (Fin n)→ℕ) (e : Event) : Prop :=
  match e with
  | .inl _ => True
  | .inr l =>
    ∃ x : Legal (k:=k), ∃ eq : x.vars=n,
      (∀ c H, ¬violation x.form x.M c H) ∧
      clean x.form ∧ x.header=header ∧
      l.request=pair x.header x.canonical.vector ∧
      l.add.leaf=cost (eq ▸ x.form)

/-- A proof-only list of measured H calls. This is not driver memory:
each call only sees its one finite wire input. -/
inductive HTrace (H : Routine) (fee : ℕ→ℕ) (header : Paper7.NativeDfsControl.Files.Word) (w : ℕ)
    (cost : Form (Fin n)→ℕ) :
    LogicalState n k → LogicalState n k → ℕ → Prop
  | nil (s) : HTrace H fee header w cost s s 0
  | cons {s y z m e t R}
      (logic : RuntimeNode.Linked header w cost s y e)
      (certificate : CertifiedEvent n k header cost e)
      (bill : t≤fee ((false::RuntimeNode.file header w s).length+1) ∧
        R≤fee ((false::RuntimeNode.file header w s).length+1))
      (call : H.takes (false::RuntimeNode.file header w s) e.wire t R)
      (next : HTrace H fee header w cost y z m) :
      HTrace H fee header w cost s z (m+1)

theorem HTrace.append {H : Routine} {fee : ℕ→ℕ} {header : Paper7.NativeDfsControl.Files.Word} {w : ℕ}
    {cost : Form (Fin n)→ℕ} {s y z : LogicalState n k} {m l : ℕ}
    (p : HTrace H fee header w cost s y m)
    (q : HTrace H fee header w cost y z l) :
    HTrace H fee header w cost s z (m+l) := by
  induction p with
  | nil => simpa using q
  | @cons source inside y m e t R logic certificate bill call chain ih =>
    simpa only [Nat.succ_add] using (HTrace.cons logic certificate bill call (ih q))

set_option maxHeartbeats 1500000 in
/-- Starting with any canonical native subtree, there exists a measured
H trajectory for every physical fork/leaf event, retaining just the live
stack and running sum. The evaluator D must supply each leaf's returned
partition count before this trajectory can be run as a full solver. -/
theorem NativeTree.has_measured_search {H : Routine} {fee : ℕ→ℕ}
    (routine : ∀ a : TotalStream k, ∃ t≤fee (a.input.length+1), ∃ R≤fee (a.input.length+1), H.takes a.input a.output t R)
    {x : Legal (k:=k)} {T} (r : NativeTree x T) (root_clean : clean x.form)
    (cost : Form (Fin x.vars)→ℕ) (w s : ℕ)
    (tail : List (RuntimeNode (Fin x.vars) x.vars k)) :
    ∃ m total, HTrace H fee x.header w cost ((x.frame,T)::tail,s) (tail,total) m := by
  induction r generalizing s with
  | leaf x term =>
    let a : Addition := ⟨w,s,cost x.form⟩
    let y := x.carried (RuntimeFrame.stackWord (tail.map Prod.fst)) a
    obtain ⟨u,hu,R,hR,ret⟩ := routine y
    have eqin := x.carried_input (.leaf x.form) tail a
    have eqout := x.leaf_event term tail a
    change H.takes y.input y.output u R at ret
    rw [show y.input=_ from eqin] at hu hR ret
    rw [show y.output=_ from eqout] at ret
    refine ⟨1,s+cost x.form,?_⟩
    exact .cons (.pop x.frame x.form tail s) ⟨x,rfl,term,root_clean,rfl,rfl,rfl⟩ ⟨hu,hR⟩ ret (.nil _)
  | fork x h split safe l r _ _ il ir =>
    let a : Addition := ⟨w,s,0⟩
    let y := x.carried (RuntimeFrame.stackWord (tail.map Prod.fst)) a
    let lc := x.child h split safe false
    let rc := x.child h split safe true
    obtain ⟨u,hu,R,hR,ret⟩ := routine y
    have ep := x.carried_input (.branch l r) tail a
    have eo := x.branch_event h split safe tail a
    change H.takes y.input y.output u R at ret
    rw [show y.input=_ from ep] at hu hR ret
    rw [show y.output=_ from eo] at ret
    have leftExists : ∃ i total, HTrace H fee x.header w cost
        ((lc.frame,l)::(rc.frame,r)::tail,s) ((rc.frame,r)::tail,total) i := by
      apply il
      exact x.child_clean h split safe false
    obtain ⟨i,total,lp⟩ := leftExists
    have rightExists : ∃ j final, HTrace H fee x.header w cost
        ((rc.frame,r)::tail,total) (tail,final) j := by
      apply ir
      exact x.child_clean h split safe true
    obtain ⟨j,final,rp⟩ := rightExists
    have fuel : lc.frame.fuel+1=x.frame.fuel := by
      have pos : 0<x.fuel := h.1
      change x.fuel-1+1=x.fuel
      omega
    have same : rc.frame.fuel=lc.frame.fuel := rfl
    exact ⟨i+j+1,final,.cons (.fork x.frame lc.frame rc.frame l r tail s fuel same) trivial ⟨hu,hR⟩ ret (lp.append rp)⟩

private def prepend {α : Type} (a : α) (more : ℕ→α) : ℕ→α
  | 0=>a
  | i+1=>more i

/-- Reindex the proof-only trajectory for CP74's measured controller.
The state and event functions are witnesses, not arrays given on input. -/
theorem HTrace.indexed {H : Routine} {fee : ℕ→ℕ} {header : Paper7.NativeDfsControl.Files.Word} {w : ℕ}
    {cost : Form (Fin n)→ℕ} {x y : LogicalState n k} {m : ℕ}
    (r : HTrace H fee header w cost x y m) :
    ∃ s : ℕ→LogicalState n k, ∃ ev : ℕ→Event, ∃ t W : ℕ→ℕ,
      s 0=x ∧ s m=y ∧
      (∀ i<m, RuntimeNode.Linked header w cost (s i) (s (i+1)) (ev i)) ∧
      (∀ i<m, CertifiedEvent n k header cost (ev i)) ∧
      (∀ i<m, t i≤fee ((false::RuntimeNode.file header w (s i)).length+1) ∧
        W i≤fee ((false::RuntimeNode.file header w (s i)).length+1)) ∧
      (∀ i<m, H.takes (false::RuntimeNode.file header w (s i)) (ev i).wire (t i) (W i)) := by
  induction r with
  | nil z =>
    exact ⟨fun _=>z,fun _=>.inl ⟨[],[],header,[],[]⟩,fun _=>0,fun _=>0,
      rfl,rfl,by simp,by simp,by simp,by simp⟩
  | @cons x y z m e t W linked certificate bill charge next ih =>
    obtain ⟨s,ev,f,R,h0,hN,hL,hC,hB,hA⟩ := ih
    refine ⟨prepend x s,prepend e ev,prepend t f,prepend W R,rfl,hN,?_,?_,?_,?_⟩
    · intro i hi
      cases i with
      | zero => simpa only [prepend,h0] using linked
      | succ j => exact hL j (Nat.lt_of_succ_lt_succ hi)
    · intro i hi
      cases i with
      | zero => exact certificate
      | succ j => exact hC j (Nat.lt_of_succ_lt_succ hi)
    · intro i hi
      cases i with
      | zero => exact bill
      | succ j => exact hB j (Nat.lt_of_succ_lt_succ hi)
    · intro i hi
      cases i with
      | zero => exact charge
      | succ j => exact hA j (Nat.lt_of_succ_lt_succ hi)

#print axioms HTrace.indexed
#print axioms NativeTree.has_measured_search
end ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
