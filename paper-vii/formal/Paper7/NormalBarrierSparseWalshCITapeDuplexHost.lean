import Paper7.NormalBarrierSparseWalshCITapeDuplexPorts

/-! Wiring, initialization and reusable calls for the stateful scanner.
The sole original input is the read-only external input tape, and all
work and append cells are initially blank. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Duplex
open WordSimulation.MultiTape QuotientRecovery QuotientRecovery.WalshTape CircuitLanguages CircuitLanguages.Preparation FiniteControl Relativized ReductionLanguages
open NativeDfsControl NativeDfsControl.Exchange CircuitLanguages.Preparation.Scratch.Map
open QuotientRecovery.Collection.Stream (Worker worker localFile)
def device (D:Decider) (o:Fin D.k):Decider:=⟨_,_,machine (worker D o),registers (0:Pc) (worker D o).entry_,0⟩
def port (D:Decider) (o:Fin D.k):Fin (device D o).k:=sink (worker D o).k

theorem initial (D:Decider) (o:Fin D.k) (x:Word):
    (device D o).initial (Fields.word x)=snapshot (worker D o) 0 (worker D o).entry_ [] 0 x 0 [] 0 := by
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,?_⟩
  · funext i;refine Fin.cases ?_ (fun i=>?_) i
    · rfl
    · refine Fin.lastCases ?_ (fun i=>?_) i
      · simp
      · simp [localFile]
  · funext i z b;change ((device D o).initial (Fields.word x)).tape i z b=(snapshot (worker D o) 0 (worker D o).entry_ [] 0 x 0 [] 0).tape i z b
    rw [source_cells];refine Fin.cases ?_ (fun i=>?_) i
    · rfl
    · refine Fin.lastCases ?_ (fun i=>?_) i
      · simp [snapshot,frame,media,RawWriter.sourceCell,Fields.word]
      · simp [snapshot,frame,localFile,Fields.word,RawWriter.sourceCell]

theorem setup (D:Decider) (o:Fin D.k) (x:Word):
    let m:=worker D o
    run (device D o).machine ((device D o).initial (Fields.word x)) 22=
      snapshot m 12 m.entry_ (box false false false false []) 0 x 0 [] 0 := by
  let m:=worker D o
  rw [initial]
  exact trans (boot_file m x) (rewind_local m 11 12 (Or.inl ⟨rfl,rfl⟩) boot x [] 0 0 9 (by decide))

theorem invoke (D:Decider) (o:Fin D.k) (a b:Word) (t W:ℕ)
    (call:FileCall.Returns D o (Fields.word (true::a)) (Fields.word (true::b)) t W) (x y:Word) (i j:ℤ):
    let m:=worker D o
    ∃u≤Controller.fee a b t,∃r,Walk m
      (snapshot m 19 m.entry_ (Controller.source true a) 0 x i y j) (snapshot m 19 r (Controller.source true b) 0 x i y j) u ∧
      Repeat.fetch m.machine (localFile m r (Controller.source true b) 0)=none := by
  let m:=worker D o
  let zero_:=fun _:Fin (FixedOrigin.binary D o).q=>false
  obtain ⟨v,cv,regs,eq_,end_,_⟩:=Collection.call D o zero_ a b t W call
  let r:=Sequential.registers false (Controller.pc done_) regs
  let A:=localFile m m.entry_ (Controller.source true a) 0
  let B:=localFile m r (Controller.source true b) 0
  have path:run m.machine A v=B:=by rw [Collection.Stream.home D o zero_ issue,Collection.Stream.home D o regs done_] at eq_;exact eq_
  have halt:Repeat.fetch m.machine B=none:=by rw [eq_,Collection.Stream.home] at end_;exact end_
  obtain ⟨u,cu,live,_,same⟩:=Sequential.earliest m.machine A v (by rw [path];exact halt)
  have part:=active m A (media x) (media y) i j u live
  rw [same,path] at part
  exact ⟨u,cu.trans cv,r,part,halt⟩

theorem returned (D:Decider) (o:Fin D.k) (x y buf:Word) (i p:ℤ) (t:ℕ)
    (run_:let m:=worker D o
      run (device D o).machine ((device D o).initial (Fields.word x)) t=snapshot m 32 m.entry_ buf p x i y 0) :
    FileCall.Returns (device D o) (port D o) (Fields.word x) (Fields.word y) t t := by
  apply FileCall.from_clock
  dsimp only at run_ ⊢;rw [run_]
  refine ⟨?_,?_,?_⟩
  · change Repeat.fetch (machine (worker D o)) (frame 32 _ _ _ _ _)=none
    rw [read_frame];rfl
  · simp [snapshot,frame,port,sink]
  · intro z b;simp [snapshot,frame,port,sink,media]

end Paper7.NormalBarrier.SparseWalshCI.Duplex
#print axioms Paper7.NormalBarrier.SparseWalshCI.Duplex.invoke
#print axioms Paper7.NormalBarrier.SparseWalshCI.Duplex.returned

