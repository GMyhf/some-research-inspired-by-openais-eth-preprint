import Paper7.GlobalParityPhysicalGcdTest

/-! Uniform binary-memory irreducibility test. Each bounded degree test owns a
separate work interval. Only the gcd flags for 1 ≤ d ≤ m/2 affect acceptance. -/
namespace Paper7.GlobalParityPhysicalCandidate
open GlobalParityPhysicalGcdTest GlobalParityModulusSelection GlobalParityModulusPowerStep
open GlobalParityExactDegree NormalBarrier.BinaryModulus NormalBarrier.BinaryModulus.Physical NormalBarrier.QuotientRecovery.BinaryBasis
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open PermissionBareRecordRelation PermissionBarePhysicalField
open scoped Classical

def stride (w : Term k) := (verdict w (.constant 0)).plus (.constant 1)
def slot (w root j : Term k) := root.plus ((stride w).times j)
def mark (w root : Term k) := slot w root w

theorem at_ (w root j : Term k) (env : Fin k→ℕ) :
    (slot w root j).eval env=root.eval env+(offset (w.eval env)+1)*j.eval env := by
  change _+((stride w).times j).eval env=_;rw [Term.times_value]
  change _+((verdict w (.constant 0)).eval env+1)*_=_;rw [verdict_value];simp only [Term.eval,Nat.zero_add]

def per (w mod_ root : Term k) : Family (k+1) :=
  GlobalParityPhysicalGcdTest.code w.up mod_.up (slot w.up root.up index) (index.plus (.constant 1))

def good (w root : Term k) : Rel k := .not (.ex w
  (.and (.not (.pure_ (less w.up ((index.plus (.constant 1)).plus (index.plus (.constant 1))))))
    (.not (.read (verdict w.up (slot w.up root.up index))))))

def code (w mod_ root : Term k) : Family k :=
  .seq (.each w (per w mod_ root)) (NativeGraphCounter.fill (.constant 1) (mark w root) (mark w root) (good w.up root.up))

theorem tested (w mod_ root : Term k) (env : Fin k→ℕ) (m : ℤ→Bool) (v : Row (n+1))
    (W : w.eval env=n+1) (positive : 1<n+1) (fit : mod_.eval env+(n+1)≤root.eval env)
    (md : Encodes m (mod_.eval env) v) :
    let out:=rows 0 m ((code w mod_ root).rows env)
    agree (root.eval env) out m ∧ (out ((mark w root).eval env)=true ↔ Irreducible (divisor v)) := by
  let h:=n+1;let s:=offset h+1;let start:=root.eval env
  let addr:=fun j:ℕ=>start+s*j
  let inv:=fun j (z:ℤ→Bool)=>agree start z m ∧ ∀i<j,z (addr i+offset h:ℕ)=checkDegree v (i+1)
  have init : inv 0 m := ⟨fun _ _=>rfl,fun _ hi=>False.elim (by omega)⟩
  have step_ (j:ℕ) (hj:j<w.eval env) (z:ℤ→Bool) (prev:inv j z) : inv (j+1) (rows 0 z ((per w mod_ root).rows (extend env j))) := by
    let t:=extend env j;let a:=slot w.up root.up (index:Term (k+1));let len:=(index:Term (k+1)).plus (.constant 1)
    have av:a.eval t=addr j := by simp only [a,t,addr,start,s,h,at_,Term.lifted,index_value,W]
    have wt:w.up.eval t=h := (Term.lifted ..).trans W
    have lt:len.eval t=j+1 := by change index.eval t+1=_;rw [index_value]
    have room:start≤addr j := Nat.le_add_right ..
    have got:=GlobalParityPhysicalGcdTest.tested w.up mod_.up a len t z v wt positive (by rw [lt];omega)
      (by rw [Term.lifted,av];exact fit.trans room) (by rw [Term.lifted];exact keepWord prev.1 fit md)
    have end_:(verdict w.up a).eval t=addr j+offset h := by rw [verdict_value,av,wt]
    rw [end_,lt,av] at got
    refine ⟨fun i hi=>(got.1 i (hi.trans_le room)).trans (prev.1 i hi),?_⟩;intro i hi
    by_cases eq:i=j
    · subst i;exact got.2
    · have le:i+1≤j := by omega
      have bound:=Nat.mul_le_mul_left s le
      rw [Nat.mul_succ] at bound
      have gap : addr i+offset h<addr j := by dsimp only [addr];dsimp only [s] at bound ⊢;omega
      exact (got.1 _ gap).trans (prev.2 i (by omega))
  let F:=Family.each w (per w mod_ root);let m1:=rows 0 m (F.rows env)
  have all_ := NativeGraphCounter.folded (per w mod_ root) w env m inv init step_
  have last:(mark w root).eval env=addr h := by rw [mark,at_,W]
  have origin:start≤addr h := Nat.le_add_right ..
  have truth : (good w.up root.up).holds (extend env 0) m1 ((mark w root).eval env) ↔ Irreducible (divisor v) := by
    rw [coprime_criterion (divisor_monic v) (by rw [divisor_degree];omega),divisor_degree]
    let t:=extend env 0
    have size:w.up.eval t=h := (Term.lifted ..).trans W
    change (¬∃i<w.up.eval t, _ ∧ _) ↔ _
    rw [size]
    have inner (i:ℕ) (inside:i<h) :
        ((.not (.pure_ (less w.up.up ((index.plus (.constant 1)).plus (index.plus (.constant 1)))))):Rel (k+2)).holds (extend t i) m1 ((mark w root).eval env) ∧
        ((.not (.read (verdict w.up.up (slot w.up.up root.up.up index)))):Rel (k+2)).holds (extend t i) m1 ((mark w root).eval env) ↔
        i+1≤h/2 ∧ checkDegree v (i+1)≠true := by
      have pos:(verdict w.up.up (slot w.up.up root.up.up index)).eval (extend t i)=addr i+offset h := by
        simp only [verdict_value,at_,Term.lifted,index_value,t,W,addr,s,h,start]
      have bound:=Nat.mul_le_mul_left s inside;rw [Nat.mul_succ] at bound
      have small : addr i+offset h<addr h := by dsimp only [addr];dsimp only [s] at bound ⊢;omega
      have bit : m1 (addr i+offset h:ℕ)=checkDegree v (i+1) := all_.2 i (show i<w.eval env from W.symm ▸ inside)
      simp only [Rel.holds,less_,Term.plus,Term.eval,Bin.eval,index_value,Term.lifted,t,W,pos,last,small,true_and,bit]
      apply and_congr_left;intro _; change (¬ h < i+1+(i+1)) ↔ i+1≤h/2; omega
    constructor
    · intro ok d pos half
      apply (check_degree v d).mp;by_contra no
      have c:d-1+1=d := by omega
      exact ok ⟨d-1,by dsimp [h];omega,(inner _ (by dsimp [h];omega)).mpr (by rw [c];exact ⟨half,no⟩)⟩
    · rintro ok ⟨i,hi,bad⟩
      obtain ⟨half,no⟩:=(inner i hi).mp bad
      exact no ((check_degree v _).mpr (ok _ (Nat.succ_pos _) half))
  have fill:=NativeGraphCounter.filled (.constant 1) (mark w root) (mark w root) (good w.up root.up) env m1 le_rfl
  simp only [code,Family.rows,rows_append]
  refine ⟨fun i hi=>(fill.1 i (by rw [last];exact hi.trans_le origin)).trans (all_.1 i hi),?_⟩
  have point := fill.2 0 (show 0<1 by decide)
  apply (congrArg (·=true) point).to_iff.trans
  rw [decide_eq_true_eq];exact truth

#print axioms tested
end Paper7.GlobalParityPhysicalCandidate
