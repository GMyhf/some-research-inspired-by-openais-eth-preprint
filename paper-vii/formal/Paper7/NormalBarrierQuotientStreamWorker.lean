import Paper7.NormalBarrierQuotientStreamControl
import Paper7.NativeDfsMeasuredIteration

/-! The stream machine invokes the real fixed-origin input/output
transducer. Each invocation is charged independently of the length
of the existing append tape. -/
namespace Paper7.NormalBarrier.QuotientRecovery.Collection.Stream
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages
open NativeDfsControl NativeDfsControl.Exchange
open CircuitLanguages.Preparation.Scratch.Map

def worker (D : Decider) (o : Fin D.k) : Worker :=
  ⟨_,_,Controller.table D o,startControl D o,slot D.k 0⟩
def decider (D : Decider) (o : Fin D.k) : Decider :=
  ⟨_,_,machine (worker D o),registers (0:Phase) (worker D o).entry_,0⟩
def export_ (D : Decider) (o : Fin D.k) : Fin (decider D o).k := Fin.last (worker D o).k

theorem src_zero (D : Decider) (o : Fin D.k) (j : Fin (worker D o).k) :
    j=(worker D o).src ↔ j.val=0 :=
  ⟨fun h => h ▸ rfl,fun h => Fin.ext h⟩

theorem home (D : Decider) (o : Fin D.k) (b : Fin (FixedOrigin.binary D o).q → Bool) (p : Mode) (x : Bits) :
    Sequential.leftState b (Controller.stage D.k p x []) = localFile (worker D o)
      (Sequential.registers false (Controller.pc p) b) x 0 := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext j
    change (large D.k (state p 0 (atHome x []))).head j = _
    rw [large_head]; simp only [ite_self]
  · funext j z b
    change (large D.k (state p 0 (atHome x []))).tape j z b = _
    rw [large_tape,Controller.uploaded]
    simp only [src_zero]
    rfl

theorem initial (D : Decider) (o : Fin D.k) (x : Bits) :
    (decider D o).initial (Fields.word x) = at_ (worker D o) 0 (worker D o).entry_ x 0 [] 0 := by
  apply config_ext
  · rfl
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [at_,frame,Fin.snoc_last]; rfl
    · simp only [at_,frame,Fin.snoc_castSucc,localFile,ite_self]; rfl
  · funext i z b
    rw [source_cells]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have nz : (Fin.last (worker D o).k).val ≠ 0 := by change (2+(D.k+D.k))*2≠0; omega
      rw [if_neg nz]
      simp only [at_,frame,Fin.snoc_last]
      rfl
    · simp only [at_,frame,Fin.snoc_castSucc,localFile,src_zero]
      rfl

theorem invoke (D : Decider) (o : Fin D.k) (x y : Bits) (t W : ℕ)
    (returns : FileCall.Returns D o (Fields.word (true::x)) (Fields.word (true::y)) t W) (xs : Bits) :
    let m := worker D o
    ∃ u ≤ Controller.fee x y t, ∃ r,
      Walk m (at_ m 0 m.entry_ (Controller.source true x) 0 xs xs.length)
        (at_ m 0 r (Controller.source true y) 0 xs xs.length) u ∧
      WalshTape.Repeat.fetch m.machine (localFile m r (Controller.source true y) 0) = none := by
  let m := worker D o
  let empty_ := fun _ : Fin (FixedOrigin.binary D o).q => false
  obtain ⟨u,ht,c,ending,halt,_⟩ := Collection.call D o empty_ x y t W returns
  let start_ := localFile m m.entry_ (Controller.source true x) 0
  let r := Sequential.registers false (Controller.pc done_) c
  let end_ := localFile m r (Controller.source true y) 0
  have ends : run m.machine start_ u = end_ := by
    rw [home D o empty_ issue,home D o c done_] at ending; exact ending
  have stopped_ : WalshTape.Repeat.fetch m.machine end_ = none := by
    rw [ending,home] at halt; exact halt
  obtain ⟨v,le,earlier,_,same⟩ := Sequential.earliest m.machine start_ u (by rw [ends]; exact stopped_)
  have result := work m start_ xs.length (stream xs) v earlier
  rw [same,ends] at result
  exact ⟨v,le.trans ht,r,result,stopped_⟩

end Paper7.NormalBarrier.QuotientRecovery.Collection.Stream

#print axioms Paper7.NormalBarrier.QuotientRecovery.Collection.Stream.invoke
