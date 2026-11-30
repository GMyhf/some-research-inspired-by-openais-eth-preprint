import TrackWord

namespace SharpETH.Compact.ActualTrack
open Paper7
open NativeDfsControl.Files
open NativeBinary PermissionCoordinateInput PermissionCoordinateBlocks
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

structure SumJob where
  p : Nat
  n : Nat
  x : Nat → Coeff p

def SumJob.data (j : SumJob) : W := words j.p j.n j.x
def SumJob.file (j : SumJob) : W := pair (tally j.p) (pair (tally j.n) j.data)

def partialAcc {p : Nat} (x : Nat → Coeff p) : Nat → Coeff p
  | 0 => 0
  | j+1 => partialAcc x j+x j

def place (p n j : Nat) := n*p+j*p
def addAt (p n j : Nat) : List Row :=
  addRows p (place p n j) (j*p) (place p n (j+1)) (place p n (j+1)+p) false
def prefixRows (p n j : Nat) : List Row :=
  zeroRows p (place p n 0) ++ (List.range j).flatMap (addAt p n)

private theorem acc_next (p n j : Nat) : place p n (j+1) = place p n j + p := by
  simp [place,Nat.add_mul,Nat.add_assoc]

theorem sum_fields (j : SumJob) (k : Nat) (h : k ≤ j.n) :
    let m := memory j.data
    let M := rows 0 m (prefixRows j.p j.n k)
    (∀ i<j.n*j.p, M i=m i) ∧
      view M (place j.p j.n k) j.p = encode j.p (partialAcc j.x k) := by
  let m := memory j.data
  induction k with
  | zero =>
    simp only [prefixRows,List.range_zero,List.flatMap_nil,List.append_nil]
    change (∀ i<j.n*j.p, rows 0 m (zeroRows j.p (place j.p j.n 0)) i=m i) ∧
      view (rows 0 m (zeroRows j.p (place j.p j.n 0))) (place j.p j.n 0) j.p = _
    constructor
    · intro i hi
      exact map_old j.p _ _ (place j.p j.n 0) _ m i (by simpa [place] using hi)
    · rw [zero_value,partialAcc,show (0:Coeff j.p)=(0:Nat) by simp,encode_cast]
  | succ k ih =>
    obtain ⟨preserve,value⟩ := ih (Nat.le_of_succ_le h)
    dsimp only at preserve value ⊢
    have code : prefixRows j.p j.n (k+1) =
        prefixRows j.p j.n k ++ addAt j.p j.n k := by
      simp [prefixRows,List.range_succ,List.flatMap_append,List.append_assoc]
    rw [code,rows_append]
    let M := rows 0 m (prefixRows j.p j.n k)
    have hi : k<j.n := Nat.lt_of_succ_le h
    have t : view m (k*j.p) j.p = encode j.p (j.x k) := by
      simpa [SumJob.data,words,Nat.mul_comm] using NativeMoment.blocks_field j.p j.n 0 k
        (fun i=>encode j.p (j.x i)) (fun i=>encode_length (j.x i)) m hi
        (memory_view j.data)
    have bound : (k+1)*j.p ≤ j.n*j.p := Nat.mul_le_mul_right _ h
    have fit : k*j.p+j.p ≤ j.n*j.p := by simpa [Nat.add_mul] using bound
    have n_le : j.n*j.p ≤ place j.p j.n (k+1) := Nat.le_add_right _ _
    have aa : place j.p j.n k+j.p ≤ place j.p j.n (k+1) := (acc_next ..).ge
    have bb : k*j.p+j.p ≤ place j.p j.n (k+1) := fit.trans n_le
    have data_ := (below_view m M (j.n*j.p) (k*j.p) j.p preserve fit).trans t
    constructor
    · intro i hi
      exact (add_old _ _ _ _ _ M false aa bb le_rfl i (hi.trans_le n_le)).trans (preserve i hi)
    · change view (rows 0 M (addAt j.p j.n k)) _ _ = _
      unfold addAt
      rw [add_value _ _ _ _ _ _ _ _ _ aa bb le_rfl value data_,partialAcc,encode_add]
      rfl

def nT : Term 2 := .var 1
def pT : Term 2 := .var 0
def placeT (p n j : Term k) : Term k := (n.times p).plus (j.times p)

theorem place_eval (p n j : Term k) (v : Fin k → Nat) :
    (placeT p n j).eval v = place (p.eval v) (n.eval v) (j.eval v) := by
  simp only [placeT,Term.plus,Term.eval,Bin.eval,Term.times_value]
  rfl

def iT : Term 3 := .var 2
def loopBody : Family 3 :=
  let p := pT.up; let n := nT.up; let i := iT
  let nxt := placeT p n (i.plus (.constant 1))
  addTemplate p (placeT p n i) (i.times p) nxt (nxt.plus p) false

def sumFamily : Family 2 :=
  .seq (zeroTemplate pT (placeT pT nT (.constant 0))) (.each nT loopBody)
def sumDest : Term 2 := placeT pT nT nT
def sv (p n : Nat) : Fin 2 → Nat := ![p,n]

theorem sum_rows (p n : Nat) :
    sumFamily.rows (sv p n) = prefixRows p n n := by
  unfold sumFamily prefixRows
  simp only [Family.rows,zero_template,place_eval]
  congr 1
  apply List.flatMap_congr
  intro i _
  simp only [loopBody,add_template,place_eval,Term.times_value,Term.lifted]
  rw [show ((placeT pT.up nT.up (iT.plus (.constant 1))).plus pT.up).eval (extend (sv p n) i) =
      (placeT pT.up nT.up (iT.plus (.constant 1))).eval (extend (sv p n) i)+p from rfl,
    place_eval, Term.lifted, Term.lifted]
  rfl

theorem prints_sum :
    Prints SumJob.file (fun j=>encode j.p (partialAcc j.x j.n)) := by
  obtain ⟨D,o,f,A,e,clk,result⟩ :=
    PermissionExposedSliceFile.ordinary sumFamily (by decide:2≤252) sumDest pT
  let dims := fun j : SumJob => sv j.p j.n
  let src := copy SumJob.file
  have ticks (i : Fin 2) : Prints SumJob.file (fun j => tally (dims j i)) := by
    fin_cases i
    · exact src.first
    · exact src.second.first
  have req := frame SumJob.file (by decide:2≤252) dims SumJob.data ticks src.second.second
  apply req.raw clk
  intro j
  have h := result (dims j) j.data
  rw [show dims j = sv j.p j.n from rfl,sum_rows, sumDest,place_eval] at h
  exact h.trans (sum_fields j j.n le_rfl).2

#print axioms sum_fields
#print axioms sum_rows
#print axioms prints_sum
end SharpETH.Compact.ActualTrack
