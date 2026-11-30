import Paper7.NativeDfsAnchorHome
import Paper7.WordMultiTapePlacedState
import Paper7.CircuitBlocksLocalExtractSpace

/-! Keep the origin track intact across every real source transition.
A final parallel rewind restores all physical heads to the fixed origin
while retaining every data cell and the original returned control. -/
namespace Paper7.NativeDfsControl.Anchor
open WordSimulation.MultiTape
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def lower (B:ℕ):Placement.Layout B (B+1):=.prefix (Nat.le_succ B)
def bank (flag:Bool):Config q k (B+1):=⟨fun _=>false,fun _=>0,fun _ z _=>flag && decide (z=0)⟩
def jacket (flag:Bool) (C:Config q k B):Config q k (B+1):=
  Placement.fill (.refl k) (lower B) (bank flag) C
def carried (M:Machine q k B):Machine q k (B+1):=
  Placement.machine (.refl k) (lower B) M

theorem upper (flag:Bool) (C:Config q k B) (i:Fin k) (z:ℤ):
    (jacket flag C).tape i z (Fin.last B)=(flag && decide (z=0)):=by
  simp [jacket,Placement.fill,Placement.Layout.refl,lower,Placement.Layout.prefix,bank]
theorem below (flag:Bool) (C:Config q k B) (i:Fin k) (z:ℤ) (h:Fin B):
    (jacket flag C).tape i z h.castSucc=C.tape i z h:=by
  simp [jacket,Placement.fill,Placement.Layout.refl,lower,Placement.Layout.prefix,h.isLt]
theorem heads (flag:Bool) (C:Config q k B):(jacket flag C).head=C.head:=rfl
theorem anchored (C:Config q k B):Anchored (Fin.last B) (jacket true C):=by
  intro i z;rw [upper,Bool.true_and]
theorem follows (M:Machine q k B) (C:Config q k B) (t:ℕ)(flag:Bool):
    run (carried M) (jacket flag C) t=jacket flag (run M C t):=Placement.run_fill .. 
theorem done_ (M:Machine q k B) (C:Config q k B)(flag:Bool):
    (carried M).table[code (read (jacket flag C))]=none↔M.table[code (read C)]=none:=by
  rw [carried,Placement.stopped_exact,jacket,Placement.restrict_fill]

def returned (M:Machine q k B):Machine (q+0+1) k (B+1):=
  Sequential.machine (carried M) (home (q:=0) (Fin.last B)) (fun _=>false)
def entry (C:Config q k B):Config (q+0+1) k (B+1):=Sequential.leftState (fun _:Fin 0=>false) (jacket true C)

theorem recentered (M:Machine q k B) (C:Config q k B) (t H W:ℕ)
    (stop_:M.table[code (read (run M C t))]=none) (bounded:Contained M C t W)
    (terminal:∀i,0≤(run M C t).head i ∧ (run M C t).head i≤(H:ℤ)):
    ∃v≤t+1+H,let S:=run (returned M) (entry C) v
      (returned M).table[code (read S)]=none ∧ S.head=(fun _=>0) ∧
      S.tape=(jacket true (run M C t)).tape ∧ Contained (returned M) (entry C) v (max W H):=by
  let X:=run M C t
  let A:=carried M
  let C':=jacket true C
  let R:=home (q:=0) (k:=k) (Fin.last B)
  let b:Fin 0→Bool:=fun _=>false
  have reached:run A C' t=jacket true X:=follows M C t true
  have stopA:A.table[code (read (run A C' t))]=none:=by rw [reached];exact (done_ M X true).mpr stop_
  have confined:Contained A C' t W:=by
    intro u hu i;rw [show run A C' u=jacket true (run M C u) from follows M C u true];exact bounded u hu i
  let Y:=Sequential.transfer b (run A C' t)
  have tags:Anchored (Fin.last B) Y:=by
    intro i z;change (run A C' t).tape i z (Fin.last B)=_;rw [reached];exact anchored X i z
  have Hs (i:Fin k):0≤Y.head i ∧ Y.head i≤(H:ℤ):=by
    change 0≤(run A C' t).head i ∧ (run A C' t).head i≤(H:ℤ);rw [reached];exact terminal i
  obtain ⟨halt,zero,media,small⟩:=finished (Fin.last B) Y tags (fun i=>(Hs i).1) H (fun i=>(Hs i).2)
  obtain ⟨v,cap,within,path⟩:=sequential_space A R b b C' t H W H confined stopA small
  refine ⟨v,cap,?_,?_,?_,within⟩
  · rw [show run (returned M) (entry C) v=_ from path,returned,Sequential.right_stopped];exact halt
  · rw [show run (returned M) (entry C) v=_ from path];exact zero
  · rw [show run (returned M) (entry C) v=_ from path]
    change (run R Y H).tape=_
    rw [media];change (run A C' t).tape=_;rw [reached]

end Paper7.NativeDfsControl.Anchor
#print axioms Paper7.NativeDfsControl.Anchor.recentered
