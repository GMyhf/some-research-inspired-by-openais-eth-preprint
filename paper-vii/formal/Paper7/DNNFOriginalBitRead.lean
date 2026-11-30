import Paper7.DNNFOriginalBitWriter

/-! Random access to a finite previous-gate table using actual binary address
wires. The selector inspects all candidate slots and accounts for equality,
selection, and accumulation without an unpriced indexed-memory primitive. -/
namespace Paper7.DNNF.OrdinaryFile.Writer
open WordSimulation WordSimulation.Arithmetic BitStream

def pattern {I : Type} : (w : ℕ) → (Fin w→I) → (Fin w→Bool) → Block I Unit
  | 0,_,_ => .constant true
  | w+1,p,b => Block.combine (fun v rest => (v == b 0) && rest) (.input (p 0))
      (pattern w (fun i => p i.succ) (fun i => b i.succ))

theorem pattern_run {I : Type} (w : ℕ) (p : Fin w→I) (b : Fin w→Bool) (v : I→Bool) :
    (pattern w p b).run v () = decide (∀ j,v (p j)=b j) := by
  induction w with
  | zero => simp [pattern,Block.run]
  | succ w ih =>
    simp only [pattern,Block.run_combine,Block.run_input,ih,Fin.forall_fin_succ]
    cases v (p 0) <;> cases b 0 <;> simp

theorem pattern_cost {I : Type} (w : ℕ) (p : Fin w→I) (b : Fin w→Bool) :
    (pattern w p b).gates = w+1 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [pattern,ih]

def addressBits {n : ℕ} (i : Fin n) (j : Fin (addressWidth n)) := i.val.testBit j.val

theorem addressBits_inj (n : ℕ) : Function.Injective (addressBits (n := n)) := by
  intro p q eq
  have lo : low (addressWidth n) p.val [] = low (addressWidth n) q.val [] := by
    rw [←digits_low,←digits_low]
    exact congrArg (fun f => List.ofFn f++[]) eq
  have hp : p.val < 2^addressWidth n := p.isLt.trans_le (Nat.le_pow_clog (by decide : 1<2) n)
  have hq : q.val < 2^addressWidth n := q.isLt.trans_le (Nat.le_pow_clog (by decide : 1<2) n)
  have E := congrArg (readLow (addressWidth n)) lo
  rw [low_inverse _ _ hp,low_inverse _ _ hq] at E
  exact Fin.ext (congrArg Prod.fst (Option.some.inj E))

def anyG {I α : Type} (f : α→Block I Unit) : List α → Block I Unit
  | [] => .constant false
  | j::js => Block.combine (· || ·) (f j) (anyG f js)

theorem anyG_run {I α : Type} (f : α→Block I Unit) (js : List α) (v : I→Bool) :
    (anyG f js).run v () = js.any (fun j => (f j).run v ()) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [anyG,ih]

theorem anyG_cost {I α : Type} (f : α→Block I Unit) (js : List α) (P : ℕ)
    (one : ∀ j,(f j).gates=P) : (anyG f js).gates = js.length*(P+1)+1 := by
  induction js with
  | nil => simp [anyG,Block.gates]
  | cons j js ih => simp only [anyG,Block.gates_combine,one,ih,List.length_cons]; ring

def readAt {I : Type} (n : ℕ) (p : Fin (addressWidth n)→I) (data : Fin n → I) : Block I Unit :=
  anyG (fun i => Block.combine (· && ·) (pattern _ p (addressBits i)) (.input (data i)))
    (List.finRange n)

theorem readAt_run {I : Type} (n : ℕ) (p : Fin (addressWidth n)→I) (data : Fin n→I) (v : I→Bool)
    (i : Fin n) (address : v ∘ p = addressBits i) : (readAt n p data).run v () = v (data i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [readAt,anyG_run,List.any_eq_true,List.mem_finRange,true_and,Block.run_combine,
    Bool.and_eq_true,pattern_run,decide_eq_true_eq,Block.run_input]
  constructor
  · rintro ⟨j,test,hit⟩
    have same := addressBits_inj n (address.symm.trans (funext test))
    exact same ▸ hit
  · intro hit
    exact ⟨i,congrFun address,hit⟩

theorem readAt_cost {I : Type} (n : ℕ) (p : Fin (addressWidth n)→I) (data : Fin n→I) :
    (readAt n p data).gates = n*(addressWidth n+3)+1 := by
  rw [readAt,anyG_cost _ _ (addressWidth n+2) (fun j => by simp [pattern_cost]),List.length_finRange]

end Paper7.DNNF.OrdinaryFile.Writer
#print axioms Paper7.DNNF.OrdinaryFile.Writer.readAt_run
