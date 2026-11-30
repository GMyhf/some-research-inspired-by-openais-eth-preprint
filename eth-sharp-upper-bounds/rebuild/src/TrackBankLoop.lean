import TrackStamp
import TrackBankEncoding
import CanonicalLoop
import Paper7.NativeDfsArchiveIndex

noncomputable section
namespace SharpETH.Compact.ActualTrack
open Paper7
open NativeDfsControl.Files SharpUpper.Canonical.Loop

structure Params where
  p : Nat
  d : Nat
  Y : Nat

def Params.file (q : Params) : List Bool := pair (tally q.p) (pair (tally q.d) (tally q.Y))

abbrev Site := Σ q : Params, Fin (q.Y+1)

def rowInput (j : Site) : List Bool :=
  pair (tally j.1.p) (pair (tally j.1.d) (tally j.2.val))
def rowOutput (j : Site) := TrackedTable.row j.1.p j.1.d j.2.val

def state (q : Params) (y : Nat) (old : List Bool) :=
  pair q.file (pair (tally y) old)

def stamps (q : Params) (j : Nat) : List Bool :=
  (List.range j).flatMap (fun y => NativeDfsControl.Archive.stamp
    (List.ofFn (TrackedLocalCall.key q.Y y)) (TrackedTable.row q.p q.d y))

theorem stamps_size (q : Params) (j : Nat) :
    (stamps q j).length = j*((q.d+1)*q.p*(q.Y+2)) := by
  induction j with
  | zero => simp [stamps]
  | succ j ih =>
    rw [stamps,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append]
    change (stamps q j).length + _ = _
    rw [ih,NativeDfsControl.Archive.row_cost,TrackedTable.row_bytes,List.length_ofFn,Nat.succ_mul]
    simp [Nat.succ_mul]

private theorem cell (q : Params) (j : Fin (q.Y+1)) :
    stamps q (j.val+1) = stamps q j.val ++
      (StampJob.mk q.Y j (TrackedTable.row q.p q.d j.val)).output := by
  unfold stamps StampJob.output StampJob.key
  rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]

/-- Plug a checked row printer into a fixed measured physical bank builder.
The incoming row is evaluated by one actual file call per y, not provided
in the measured (p,d,Y) input. This theorem is conditional on that row printer. -/
theorem computes_bank_of_row (rowGen : Computes rowInput rowOutput) :
    Computes Params.file (fun q => (TrackedLocalCall.archive q.p q.d q.Y ⟨0,Nat.zero_lt_succ _⟩).bank) := by
  let n := fun q : Params => q.Y+1
  let tr := fun q j => state q j (stamps q j)
  let α := Site × List Bool
  let src := fun a : α => false::state a.1.1 a.1.2.val a.2
  have rd : Prints src (fun a=>state a.1.1 a.1.2.val a.2) := dropOne (fun _ : α => false) _
  have par : Prints src (fun a=>a.1.1.file) := rd.first
  have y : Prints src (fun a=>tally a.1.2.val) := rd.second.first
  have Y : Prints src (fun a=>tally a.1.1.Y) := par.second.second
  have p : Prints src (fun a=>tally a.1.1.p) := par.first
  have d : Prints src (fun a=>tally a.1.1.d) := par.second.first
  have old : Prints src (fun a=>a.2) := rd.second.second
  have rc := (p.both (d.both y)).computes.then_ (rowGen.reindex (fun a : α => a.1))
  let f := fun a : α => StampJob.mk a.1.1.Y a.1.2 (rowOutput a.1)
  have sc : Computes src (fun a=>(f a).output) :=
    (Y.computes.both (y.computes.both rc)).then_ ((prints_stamp.reindex f).computes)
  have app := old.computes.append sc
  have leftover := (Y.both y).then_ (difference (fun a : α => tally a.1.1.Y)
    (fun a=>tally a.1.2.val))
  have flag : Prints src (fun a=>[decide (a.1.2.val+1=n a.1.1)]) := by
    apply (leftover.ifEmpty (constant src [true]) (constant src [false])).congr
    intro a
    have le := Nat.le_of_lt_succ a.1.2.isLt
    have eq : a.1.1.Y-a.1.2.val=0 ↔ a.1.2.val+1=n a.1.1 := by dsimp [n]; omega
    change (if (tally ((tally a.1.1.Y).length-(tally a.1.2.val).length)).length=0 then [true] else [false]) = _
    simp only [tally,List.length_replicate,eq]
    split <;> simp_all
  let m := fun a : Site => (a,stamps a.1 a.2.val)
  have step :
      Computes (fun a : Site => false::tr a.1 a.2.val)
        (fun a => decide (a.2.val+1=n a.1)::tr a.1 (a.2.val+1)) := by
    apply ((flag.computes.append (par.computes.both (y.successor.computes.both app))).reindex m).congr
    intro a
    change decide (a.2.val+1=n a.1) :: state a.1 (a.2.val+1)
      (stamps a.1 a.2.val++(f (m a)).output) = _
    change _ = decide (a.2.val+1=n a.1) :: state a.1 (a.2.val+1) (stamps a.1 (a.2.val+1))
    rw [cell a.1 a.2]
    rfl
  have base (q : Params) : q.p+q.d+q.Y+1 ≤ (tr q 0).length := by
    simp [tr,state,Params.file,NativeDfsLeaf.Product.pair_size,tally,stamps]
    omega
  have loop := computes_trajectory n tr (fun _=>Nat.zero_lt_succ _) (B:=16) (e:=4) (by
    intro q
    let s := (tr q 0).length+1
    have b : q.Y+1≤s := by have := base q; dsimp [s]; omega
    have e : s≤s^4 := by
      have h : 1≤s := by dsimp [s]; omega
      calc
        s = s*1 := (Nat.mul_one _).symm
        _ ≤ s*s^3 := Nat.mul_le_mul_left s (Nat.one_le_pow 3 s h)
        _ = s^4 := by ring
    change q.Y+1≤16*s^4
    exact b.trans (e.trans (by omega))) (by
    intro q j hj
    let s := (tr q 0).length+1
    have b := base q
    have qs : q.p≤s ∧ q.d+1≤s ∧ q.Y+2≤s ∧ j≤s := by
      dsimp [n] at hj; dsimp [s]; omega
    have P := Nat.mul_le_mul (Nat.mul_le_mul qs.2.1 qs.1) qs.2.2.1
    have T := Nat.mul_le_mul qs.2.2.2 P
    have dim : (q.file).length ≤ 4*s := by
      simp [Params.file,NativeDfsLeaf.Product.pair_size,tally]
      dsimp [s]; omega
    have h : 1≤s := by dsimp [s]; omega
    have pow : s≤s^4 := by
      calc
        s = s*1 := (Nat.mul_one _).symm
        _ ≤ s*s^3 := Nat.mul_le_mul_left s (Nat.one_le_pow 3 s h)
        _ = s^4 := by ring
    have ts : (stamps q j).length≤s^4 := by
      rw [stamps_size]
      exact T.trans_eq (by ring)
    change (state q j (stamps q j)).length ≤ 16*s^4
    simp [state,NativeDfsLeaf.Product.pair_size,tally]
    omega) step
  have start : Computes Params.file (fun q=>tr q 0) :=
    ((copy Params.file).both ((constant Params.file []).both (constant Params.file []))).computes
  have fin : Computes (fun q => tr q (n q)) (fun q=>stamps q (n q)) :=
    (copy (fun q=>tr q (n q))).computes.second.second
  exact ((start.then_ loop).then_ fin).congr
    (by intro q; exact (TrackBankEncoding.bytes q.p q.d q.Y ⟨0,Nat.zero_lt_succ _⟩).symm)

#print axioms computes_bank_of_row
end SharpETH.Compact.ActualTrack
