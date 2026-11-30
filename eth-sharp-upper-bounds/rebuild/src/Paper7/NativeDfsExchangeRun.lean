import Paper7.NativeDfsStateExchange

namespace Paper7.NativeDfsControl.Exchange
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl
open CircuitLanguages.Preparation.Scratch.Map
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def width (x y:Bits):ℕ:=max x.length y.length
def finished (y:Bits):Head→ℤ→Cell:=
  fun i z b=>if i=0 then cell y z b else if i=1 then false else mark true z b

theorem tagged (x y:Bits):
    step real (state stamp 0 (atHome x y))=state scan 0 (media x y true 0):=by
  have h:=motion stamp scan 0 (atHome x y) 1 (painter (fun i=>atHome x y i 0) true) rfl
  rw [marked] at h;exact h

theorem forward (x y:Bits) (j:ℕ) (hj:j<width x y):
    step real (state scan j (media x y true j))=state scan (j+1:ℕ) (media x y true (j+1)):=by
  let f:=media x y true j
  have go:(f 0 j 1||f 1 j 1)=true:=by
    change ((if (j:ℤ)<j then _ else cell x j 1)||(if (j:ℤ)<j then false else cell y j 1))=true
    rw [if_neg (lt_irrefl _),if_neg (lt_irrefl _),live,live,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    exact lt_max_iff.mp hj
  have move:=motion scan scan j f 2 (copy (fun i=>f i j)) (by
    change (if f 0 j 1||f 1 j 1 then some _ else some _)=_;rw [if_pos go])
  rw [show writeAt f j (copy (fun i=>f i j))=media x y true (j+1) from advanced x y j] at move
  exact move

theorem copied (x y:Bits):
    run real (state scan 0 (media x y true 0)) (width x y)=state scan (width x y) (finished y):=by
  have forwards (j:ℕ) (hj:j≤width x y):run real (state scan 0 (media x y true 0)) j=state scan j (media x y true j):=by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [run,ih (by omega)];exact forward x y j (by omega)
  exact (forwards _ le_rfl).trans (congrArg (state scan (width x y)) (complete x y))

theorem turn (x y:Bits):
    step real (state scan (width x y) (finished y))=state rewind (width x y) (finished y):=by
  let s:=width x y;let f:=finished y
  have end_:f 0 s 1=false:=by
    change cell y (s:ℤ) 1=false
    exact past y (by change (y.length:ℤ)≤((max x.length y.length:ℕ):ℤ);omega) 1
  have exec:driver scan emptyRegs (fun i=>f i s)=some (drive rewind 1 (fun i=>f i s)):=by
    change (if f 0 s 1||false then some _ else some _)=_;rw [end_];rfl
  have back:=motion scan rewind s f 1 _ exec
  rw [unchanged] at back;exact back

theorem backward (y:Bits) (j:ℕ):
    step real (state rewind ((j+1:ℕ):ℤ) (finished y))=state rewind j (finished y):=by
  let f:=finished y;let z:=((j+1:ℕ):ℤ)
  have off:f 2 z 0=false:=by change (true&&decide (z=0))=false;rw [decide_eq_false (by dsimp [z];omega)];rfl
  have exec:driver rewind emptyRegs (fun i=>f i z)=some (drive rewind 0 (fun i=>f i z)):=by
    change (if f 2 z 0 then some (drive start 1 (painter (fun i=>f i z) false)) else some (drive rewind 0 (fun i=>f i z)))=_;rw [if_neg (by rw [off];decide)]
  have result:=motion rewind rewind z f 0 _ exec
  rw [unchanged] at result
  exact result.trans (congrArg (fun h=>state rewind h f) (show z+displacement 0=(j:ℤ) by change z+(-1)=j;dsimp [z];omega))

theorem back_home (y:Bits) (j:ℕ):
    run real (state rewind j (finished y)) j=state rewind 0 (finished y):=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [show j+1=1+j by omega,Sequential.run_add]
    rw [show run real (state rewind ((1+j:ℕ):ℤ) (finished y)) 1=state rewind j (finished y) by
      rw [Nat.add_comm 1 j];exact backward y j,ih]

theorem release (y:Bits):step real (state rewind 0 (finished y))=state start 0 (atHome y []):=by
  have result:=motion rewind start 0 (finished y) 1 (painter (fun i=>finished y i 0) false) rfl
  rw [show writeAt (finished y) 0 (painter (fun i=>finished y i 0) false)=atHome y [] from cleared y] at result
  exact result

def sweepTime (x y:Bits):ℕ:=1+width x y+1+width x y+1
theorem swapped (x y:Bits):
    run real (state stamp 0 (atHome x y)) (sweepTime x y)=state start 0 (atHome y []):=by
  rw [sweepTime,run,Sequential.run_add,run,Sequential.run_add]
  rw [show run real (state stamp 0 (atHome x y)) 1=state scan 0 (media x y true 0) from tagged x y,copied,turn,back_home,release]

end Paper7.NativeDfsControl.Exchange
#print axioms Paper7.NativeDfsControl.Exchange.swapped
