import Paper7.CircuitLanguagePrimeRound
import Paper7.CircuitLanguagePrimeStopping
import Paper7.CircuitLanguagePrimeRoot
import Paper7.CircuitLanguagePrimeQuantity
import Paper7.CircuitLanguageSparseCalls

/-! One ordinary generator on the original word. It extracts its
integer root, computes the quota, visits increasing candidates, and
halts at exactly the required list of self-delimited records. -/
namespace Paper7.CircuitLanguages.Preparation.PrimeStream
open Relativized Counter ReductionLanguages
set_option maxRecDepth 10000
set_option maxHeartbeats 7500000

def tally (x : Input) (d i : ℕ) := (PrimeStop.found (i+2)).flatMap (bytes x d)
def stage (x : Input) (d Q i : ℕ) := hold x.1 d (Q-(PrimeStop.found (i+2)).length) (i+2) 0 0 (tally x d i) 0
def limit (n d : ℕ) := n+d+Sparse.limit (Sparse.quantity n d)+1
def sweep := Control.loopPiece (fun s : Snap 18=>!(s.zero 14)) round_
def sweepFee (n d : ℕ) := let B:=limit n d;B*(roundFee B+2)
def machine (k : ℕ) := ((readRoot k).thenDo (.arith quota)).thenDo sweep
def rawFee (k n : ℕ) := let d:=Fields.root k n;rootFee n k+1+quotaFee n d+1+sweepFee n d

theorem sweep_run (x : Input) (d : ℕ) (A : Word→Bool) :
    let Q:=Sparse.quantity x.1 d
    Runs sweep x A (hold x.1 d Q 2 0 0 [] 0)
      (hold x.1 d 0 (PrimeStop.stop Q) 0 0 (Scratch.Map.records (Sparse.questions x.2 d)) 0) (sweepFee x.1 d) := by
  let n:=x.1
  let Q:=Sparse.quantity n d
  let N:=PrimeStop.stop Q-2
  let B:=limit n d
  have positive : 0<Q:=Nat.succ_pos _
  have lower:=PrimeStop.base Q positive
  have term : N+2=PrimeStop.stop Q:=Nat.sub_add_cancel lower
  have cap:=PrimeStop.cap Q
  have maximum : N≤B:=by dsimp only [N,B,limit,Q] at *;omega
  let s:=stage x d Q
  have en (i : ℕ) (lo : i<N) : Control.guardAt (fun sn : Snap 18=>!(sn.zero 14)) x (s i)=true := by
    have before:=PrimeStop.before Q (i+2) (by omega)
    change (!(decide (Q-(PrimeStop.found (i+2)).length=0)))=true
    simp [show Q-(PrimeStop.found (i+2)).length≠0 from by omega]
  have stop : Control.guardAt (fun sn : Snap 18=>!(sn.zero 14)) x (s N)=false := by
    change (!(decide (Q-(PrimeStop.found (N+2)).length=0)))=false
    rw [term,PrimeStop.complete];simp
  have body (i : ℕ) (lo : i<N) : Runs round_ x A (s i) (s (i+1)) (roundFee B) := by
    let p:=i+2
    have hp : p≤B:=by dsimp only [p,B,limit,Q] at *;omega
    have a:=round_run x d (Q-(PrimeStop.found p).length) p B (tally x d i) A (by dsimp [p];omega)
      (by dsimp [B,limit,n];omega) (by dsimp [B,limit];omega) hp
    have same : s (i+1)=
        hold n d ((Q-(PrimeStop.found p).length)-(Sparse.trial p).toNat) (p+1) 0 0 (tally x d i++added x d p) 0 := by
      change hold n d (Q-(PrimeStop.found (p+1)).length) (p+1) 0 0 ((PrimeStop.found (p+1)).flatMap (bytes x d)) 0=_
      rw [PrimeStop.next]
      cases h:Sparse.trial p <;>simp [h,tally,p,added,List.flatMap_append,Nat.sub_sub]
    rw [same];exact a
  have all_:=Control.rounds _ round_ x A N (roundFee B) s en stop body
  have first : s 0=hold n d Q 2 0 0 [] 0 := by
    simp only [s,stage,tally,Nat.zero_add,PrimeStop.two,List.length_nil,Nat.sub_zero,List.flatMap_nil];rfl
  have last_ : s N=hold n d 0 (PrimeStop.stop Q) 0 0 (Scratch.Map.records (Sparse.questions x.2 d)) 0 := by
    simp only [s,stage,tally,term,PrimeStop.exact_list,(Sparse.exact_list Q).1,Nat.sub_self,Sparse.questions,Scratch.Map.records,
      List.flatMap_map];rfl
  rw [first,last_] at all_
  exact run_more all_ (Nat.mul_le_mul_right _ maximum)

def boot (k : ℕ) := (readRoot k).thenDo (.arith quota)
def bootFee (k n : ℕ) := rootFee n k+1+quotaFee n (Fields.root k n)

theorem started (k : ℕ) (x : Input) (A : Word→Bool) :
    let n:=x.1
    let d:=Fields.root k n
    Runs (boot k) x A Data.empty (hold n d (Sparse.quantity n d) 2 0 0 [] 0) (bootFee k n) := by
  let n:=x.1
  let d:=Fields.root k n
  let Q:=Sparse.quantity n d
  let i:=hold n d 0 0 0 0 [] 0
  let j:=hold n d Q 2 0 0 [] 0
  have root_ : Runs (readRoot k) x A Data.empty i (rootFee n k):=root_control x k A
  obtain ⟨t,le,h⟩:=quota_run n d []
  have counted : Runs (.arith quota) x A i j (quotaFee n d):=run_more (run_arith x A 0 h) le
  exact run_join (a:=readRoot k) (b:=.arith quota) root_ counted

theorem joined (k : ℕ) (x : Input) (A : Word→Bool) :
    let n:=x.1
    let d:=Fields.root k n
    let Q:=Sparse.quantity n d
    Runs (machine k) x A Data.empty (hold n d 0 (PrimeStop.stop Q) 0 0 (Scratch.Map.records (Sparse.questions x.2 d)) 0) (rawFee k n) := by
  exact run_join (a:=boot k) (b:=sweep) (started k x A) (sweep_run x (Fields.root k x.1) A)

theorem raw (k : ℕ) (x : Input) (A : Word→Bool) :
    ∃s : Data 18,Runs (machine k) x A Data.empty s (rawFee k x.1) ∧ s.word=Batch.source x k :=
  ⟨_,joined k x A,rfl⟩

theorem digit_step (c : Code r p) (x : Input) (A : Word→Bool) (s : State r p) :
    (tick c x A s).reversed.length≤s.reversed.length+1 := by
  unfold tick
  cases op : c.fetch s.pc (snapshot x s) with
  | stop=>exact Nat.le_succ _
  | move e=>cases h:e.emit <;> simp [edit,emit,h]
  | ask _ _=>simp

theorem digit_count {a : Piece r} {x : Input} {A : Word→Bool} {s t : Data r} {T : ℕ} (R : Runs a x A s t T) :
    t.word.length≤s.word.length+T := by
  obtain ⟨pc,u,le,path,_⟩:=R
  have count (m : ℕ) : (steps a.code x A (s.atPC a.code.first) m).reversed.length≤s.word.length+m := by
    induction m with
    | zero=>simp [steps,Data.atPC]
    | succ m ih=>exact (digit_step a.code x A _).trans (Nat.succ_le_succ ih)
  have j:=count u
  rw [path] at j
  simpa only [Data.atPC,List.length_reverse] using j.trans (Nat.add_le_add_left le _)

def charged (k n : ℕ) := rawFee k n+rawFee k n+4
theorem printed (k : ℕ) : PrintsWithin (warm (machine k)) (port 18) (fun x=>Fields.word (Batch.source x k)) (charged k) := by
  apply compiled_print (machine k) _ (rawFee k) (rawFee k)
  · intro x;obtain ⟨s,run_,out⟩:=raw k x (fun _=>false);rw [Fields.bits_word];exact ⟨s,run_,out⟩
  · intro x;obtain ⟨s,run_,out⟩:=raw k x (fun _=>false)
    have le:=digit_count run_
    rw [out] at le
    simpa only [Fields.word,Data.empty,List.length_nil,Nat.zero_add] using le

end Paper7.CircuitLanguages.Preparation.PrimeStream
#print axioms Paper7.CircuitLanguages.Preparation.PrimeStream.printed
