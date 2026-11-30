import Paper7.AlgebraPermissionModulusOriginal

/-! The fixed machine starts from the original public number of
edges alone, constructs the search masks, and writes all coefficients
of the lifted modulus to adjacent actual output locations. -/
namespace Paper7.PermissionModulusMachine
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat PermissionModulusSchedule
  PermissionModulusFlag PermissionModulusOriginal PermissionModulusTest PermissionModulusPredicate
  QuadraticVerifier.RankReduction.Tape
def base (s:ℕ):=PermissionModulusDigits.dest (width s) (count s)
def baseT (s:Term h):Term h:=PermissionModulusDigits.destT (widthT s) (countT s)
def outputT (s j:Term h):Family h:=(testT s j).program ((baseT s).plus j)
def writeT (s:Term h):Family h:=.each ((widthT s).plus (.constant 1)) (outputT s.up index)
def allT (s:Term h):Family h:=.seq (PermissionModulusDigits.fullT (widthT s) (countT s)) (writeT s)
theorem address (s:Term h) (v:Fin h→ℕ):(baseT s).eval v=base (s.eval v):=by
  simp only [baseT,PermissionModulusDigits.destT,Term.plus,Term.times_value,Term.eval,Bin.eval,width_value,count_value,base,PermissionModulusDigits.dest]

theorem bits (n d:ℕ) (m:ℤ→Bool) (part:ℕ→List Row) (value:ℕ→Bool)
    (each:∀i,i<n → ∀b:ℤ→Bool,(∀j:ℕ,j<d → b j=m j) →
      let o:=rows 0 b (part i)
      o (d+i:ℕ)=value i ∧ ∀j:ℕ,j<d+i → o j=b j):
    let o:=rows 0 m ((List.range n).flatMap part)
    (∀j:ℕ,j<d → o j=m j) ∧ ∀i,i<n → o (d+i:ℕ)=value i:=by
  induction n with
  | zero=>simp [rows]
  | succ n ih=>
    let b:=rows 0 m ((List.range n).flatMap part)
    have prev:=ih (fun i hi=>each i (by omega))
    obtain ⟨result_,saved⟩:=each n (by omega) b prev.1
    dsimp only;simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
    refine ⟨fun j hj=>(saved j (by omega)).trans (prev.1 j hj),?_⟩
    intro i hi;by_cases last:i=n
    · subst i;exact result_
    · have lt:i<n:=by omega
      exact (saved (d+i) (by omega)).trans (prev.2 i lt)

theorem result (s:Term h) (v:Fin h→ℕ) (m:ℤ→Bool):
    let S:=s.eval v;let o:=rows 0 m ((allT s).rows v)
    ∀j,j<width S+1 → o (base S+j:ℕ)=bit ((original S).coeff j):=by
  let S:=s.eval v;let D:=width S;let Q:=count S;let d:=base S
  let raw:=rows 0 m (PermissionModulusDigits.code_ D Q)
  have data:Data D Q raw:=fun a j ha hj=>PermissionModulusDigits.digits D Q m a j ha hj
  let part:=fun j=>(outputT s.up index).rows (extend v j)
  have each (i:ℕ) (_:i<D+1) (b:ℤ→Bool) (old:∀j:ℕ,j<d → b j=raw j):
      let o:=rows 0 b (part i)
      o (d+i:ℕ)=bit ((original S).coeff i) ∧ ∀j:ℕ,j<d+i → o j=b j:=by
    let v':=extend v i
    let dest:Term (h+1):=(baseT s.up).plus index
    have got:=chosen_bit s.up index v' raw (by simpa only [v',Term.lifted] using data)
    have place:dest.eval v'=d+i:=by change (baseT s.up).eval v'+index.eval v'=d+i;rw [address];simp only [v',Term.lifted,idx];rfl
    have bound:PermissionModulusDigits.dest (width (s.up.eval v')) (count (s.up.eval v'))≤dest.eval v':=by
      rw [place];simp only [v',Term.lifted];exact Nat.le_add_right _ _
    have done_:=(testT s.up index).exec dest v' raw _ bound got.1 b (by simpa only [v',Term.lifted] using old)
    rw [got.2] at done_
    simpa only [place,v',Term.lifted,idx] using done_
  dsimp only;simp only [allT,writeT,Family.rows,PermissionModulusDigits.printed,width_value,count_value,
    Term.plus,Term.eval,Bin.eval,rows_append]
  exact (bits (D+1) d raw part (fun i=>bit ((original S).coeff i)) each).2

@[irreducible] def machineFamily:Family 1:=allT (.var 0)
theorem physical:∃C h:ℕ,∀s N:ℕ,s≤N → ∀m:ℤ→Bool,∃t,t≤C*(N+1)^h ∧
    let F:=machineFamily;let v:Fin 1→ℕ:=fun _=>s
    let R:=run F.machine (F.boot v m) t
    let out:=fun z=>R.tape ((RecordSource.Physical.Producer.rear (1+F.recordPrinter.scratch)).slot 3) z 0
    (original s).natDegree=4*Nat.clog 2 (max 2 s) ∧ Irreducible (original s) ∧
      (∀j,j<width s+1 → out (base s+j:ℕ)=bit ((original s).coeff j)) ∧ F.machine.table[code (read R)]=none:=by
  let F:=machineFamily;obtain ⟨C,h,exec_⟩:=F.physical;refine ⟨C,h,?_⟩
  intro s N bound m;let v:Fin 1→ℕ:=fun _=>s
  obtain ⟨t,ht,done_,halt⟩:=exec_ v N (fun _=>bound) m
  refine ⟨t,ht,degrees s,irreducible s,?_,halt⟩
  rw [funext done_];rw [show F=allT (.var 0) from by unfold F machineFamily;rfl]
  exact result (.var 0) v m
#print axioms result
#print axioms physical
end Paper7.PermissionModulusMachine
