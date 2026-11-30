import Paper7.NormalBarrierQuotientWalshFlagValues
import Paper7.NormalBarrierQuotientWalshCompareReturn
import Paper7.NormalBarrierQuotientWalshSingleInput

/-! The genuine last butterfly configuration is the initial tape media of
the comparison pass. The same finite device accepts the raw Boolean sample
file and returns its selected comparison bitmap as a standard binary file. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming QuadraticVerifier
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeDfsControl

def inner := Placement.Layout.prefix (by decide : 3≤4)
def flagScan (same : Bool) := Placement.machine inner (.refl 4) (CheckWords.both same)
def flagProcessor (same : Bool) : Processor :=
  ⟨_,Sequential.machine fft.machine (flagScan same) CheckWords.initial_,
     Sequential.registers false fft.entry_ CheckWords.initial_⟩
def flagPort (same : Bool) : Fin (binary (flagProcessor same)).k := TrackPairs.index (3:Fin 5) (0:Fin 2)
def flagBudget (k : ℕ) := budget k+1+CheckWords.readCost k (2^k)

theorem delivered (same : Bool) (h : X k → Bool) :
    let M := binary (flagProcessor same)
    ∃ t ≤ flagBudget k, FileCall.Returns M (flagPort same) (source h) (Fields.word (CheckWords.flags same h)) t (flagBudget k) := by
  let p := flagProcessor same
  let xs := (cube k).map h
  let ws := (cube k).map (FastWalsh.coefficient (indicator h))
  let r := CheckWords.first_ h
  let ds := IntegerFile.pack (k+1) ws
  let src := encoded k xs
  let I := data fft src k
  let H := finish_ h
  let J := Sequential.transfer CheckWords.initial_ H
  have start : I=Repeat.frame false (Files.media (Files.dup (IntegerFile.pack (k+1) (table [indicator h]))) Files.reusable.entry_) 0 (Repeat.tickets k) := by
    dsimp only [I,src,xs];rw [indicator_file]
    apply Config.mk.injEq .. |>.mpr
    refine ⟨rfl,?_,rfl⟩
    funext i;refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [Files.media,Files.dup,Fin.snoc_last,Fin.snoc_castSucc]
  have hand : Placement.restrict inner (.refl 4) J=Files.media (Files.dup ds) CheckWords.initial_ := by
    apply Config.mk.injEq .. |>.mpr
    refine ⟨rfl,?_,?_⟩
    · funext i;fin_cases i <;> rfl
    · funext i z b;fin_cases i <;>rfl
  obtain ⟨t,ct,path,stop,_⟩ := Repeat.transform h
  have ft : run fft.machine I t=H := by rw [start];exact path
  have wlen : ws.length=2^k := (List.length_map ..).trans (cube_size k)
  obtain ⟨vs,hv⟩ := CheckWords.cube_head k
  let tail := vs.map (FastWalsh.coefficient (indicator h))
  have data_ : ws=r::tail := by dsimp only [ws,r,tail,CheckWords.first_];rw [hv,List.map_cons]
  have response := CheckWords.returned same k r tail
  dsimp only at response
  rw [←data_] at response
  obtain ⟨u,cu,halt,home,cells⟩ := response
  let S := run (flagScan same) J u
  have view : Placement.restrict inner (.refl 4) S=run (CheckWords.both same) (Files.media (Files.dup ds) CheckWords.initial_) u := by
    dsimp only [S,flagScan];rw [Placement.run_exact,hand]
  have ended : Repeat.fetch (flagScan same) S=none := (Placement.stopped_exact inner (.refl 4) _ S).mpr (view.symm ▸ halt)
  obtain ⟨j,cj,term,joined_⟩ := Sequential.stopped_composition fft.machine (flagScan same) CheckWords.initial_
    CheckWords.initial_ I t u (by rw [ft];exact stop) (by rw [ft];exact ended)
  rw [ft] at joined_
  have backend : run p.machine (data p src k) j=Sequential.rightState H.register S := joined_
  obtain ⟨v,cv,s,run_,done_,observed⟩ := execute p k xs j (Sequential.rightState H.register S) backend (backend ▸ term)
  have xslen : xs.length=2^k := (List.length_map ..).trans (cube_size k)
  rw [xslen] at cv;rw [wlen] at cu
  have pay : v≤flagBudget k := by
    dsimp only [budget,flagBudget];omega
  let M := binary p
  have headS : S.head 2=0 := (congrArg (fun A => A.head 2) view).trans home
  have tapeS (z : ℤ) : S.tape 2 z=sourceGlyph (CheckWords.flags same h) z :=
    (congrArg (fun A => A.tape 2 z) view).trans (cells z)
  have head_ : s.head 3=0 := (congrArg (fun A => A.head 2) observed).trans headS
  have tape_ (z : ℤ) : s.tape 3 z=sourceGlyph (CheckWords.flags same h) z :=
    (congrArg (fun A => A.tape 2 z) observed).trans (tapeS z)
  change run M.machine (M.initial (source h)) v=TrackPairs.media (b:=2) (Sequential.rightState (ctrl 6) s) at run_
  refine ⟨v,pay,Files.space_mono (FileCall.from_clock M (flagPort same) _ _ v ⟨done_,?_,?_⟩) pay⟩
  · rw [run_];simp only [flagPort,TrackPairs.media,TrackPairs.coordinates_index,Sequential.rightState];exact head_
  · intro z b;rw [run_]
    simp only [flagPort,TrackPairs.media,TrackPairs.coordinates_index,Sequential.rightState,tape_]
    fin_cases b <;>rfl

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader.delivered
