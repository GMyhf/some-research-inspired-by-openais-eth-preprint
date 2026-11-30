import Paper7.NativeValueContractionWitness

/-! Count the original descendant contraction, coordinate by coordinate,
with one fixed #P machine using the canonical O1 count-bit oracle. Its
witness bijection includes edge choices and the real fresh threshold. -/
noncomputable section
namespace Paper7.NativeValueOracle.Contraction
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages PermissionModulusSchedule
open scoped BigOperators
set_option maxHeartbeats 2500000
variable {α:Type} (node:α→Leaf)

def Address.coordinate (q:Address node) (x:Element q.leaf.n.scale q.w q.leaf.n.ell):FinitePrecision.Word q.w:=
  PermissionJetRingRegisters.array _ (PermissionModulusLift.monic _) (real_degree _) x q.r.val q.i.val

def reverseEquiv (w:ℕ):(Fin w→Bool)≃(Fin w→Bool):=
  {toFun:=fun f i=>f i.rev,invFun:=fun f i=>f i.rev,
   left_inv:=fun f=>funext (fun i=>congrArg f (Fin.rev_rev i)),right_inv:=fun f=>funext (fun i=>congrArg f (Fin.rev_rev i))}

def Address.fields (q:Address node):(Fin q.N→Bool)≃(q.leaf.assignment×(Fin q.w→Bool)):=
  (GlobalParityModulusCoins.cut q.E q.w).trans ((Equiv.refl _).prodCongr (reverseEquiv q.w))

theorem term (q:Address node) (y:Fin q.N→Bool):
    (test node ⟨q,y⟩).array.verdict=true ↔ FiniteThreshold.number ((Address.fields node q) y).2<
      (Address.coordinate node q (q.leaf.φ (NativeCount.assignmentWeight q.leaf.network ((Address.fields node q) y).1))).val:=by
  let m:=mask_ node ⟨q,y⟩
  change decide (FiniteThreshold.number (fresh_ node ⟨q,y⟩)<(Address.coordinate node q (∏i,(Mask.bank node m).factor i)).val)=true ↔ _
  rw [decide_eq_true_eq,Mask.total];rfl

theorem coordinate_sum (q:Address node):Address.coordinate node q q.leaf.result=
    (Nat.card {w:q.leaf.assignment×(Fin q.w→Bool)//FiniteThreshold.number w.2<
     (Address.coordinate node q (q.leaf.φ (NativeCount.assignmentWeight q.leaf.network w.1))).val}:FinitePrecision.Word q.w):=by
  let s:=q.leaf.n.scale;let ell:=q.leaf.n.ell
  let f:=PermissionModulusLift.lifted s;let hm:=PermissionModulusLift.monic s
  let deg:=real_degree s;let index_:Fin (n0 s+1):=Fin.cast (dim s) q.i
  let basis:=NativeOrder.twoBasis hm (show 0<f.natDegree by rw [deg];omega) ell
  let idx:=((finCongr deg).symm index_,q.r)
  let reduce:=NativeWords.reduce (Integral s ell) q.w
  have value (v:Integral s ell):Address.coordinate node q (q.leaf.φ v)=NativeCount.coordinate basis q.w idx (reduce v):=by
    change PermissionJetRingRegisters.array f hm deg (Placed.reduceAt f q.w ell v) q.r index_=_
    rw [PermissionJetRingRegisters.component]
    exact NativeWordJet.original_coordinate f hm deg q.w ell (reduce v) index_ q.r
  change Address.coordinate node q (q.leaf.φ (NativeNetwork.contraction q.leaf.network))=_
  simp only [value]
  have sum_:reduce (NativeNetwork.contraction q.leaf.network)=∑x:q.leaf.assignment,reduce (NativeCount.assignmentWeight q.leaf.network x):=by
    rw [NativeNetwork.contraction,map_sum]
    apply Finset.sum_congr
    · ext x;simp only [Finset.mem_univ]
    · intro x _;rfl
  rw [sum_];exact NativeCount.threshold_paths basis q.w idx _

theorem actual_count (q:Address node):Address.coordinate node q q.leaf.result=
    (Nat.card {y:Fin q.N→Bool//(test node ⟨q,y⟩).array.verdict=true}:FinitePrecision.Word q.w):=by
  rw [coordinate_sum node q];apply congrArg (fun n:ℕ=>(n:FinitePrecision.Word q.w));symm
  apply Nat.card_congr;exact Equiv.subtypeEquiv (Address.fields node q) (term node q)

theorem original (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Archived.OriginalComputes (Mask.read_ node)):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧ ∀q:Address node,
      (F (Fields.word q.file):FinitePrecision.Word q.w)=Address.coordinate node q q.leaf.result:=by
  obtain ⟨F,member,same⟩:=count_file node O std roots
  exact ⟨F,member,fun q=>by rw [same,actual_count node q]⟩

end Paper7.NativeValueOracle.Contraction
#print axioms Paper7.NativeValueOracle.Contraction.original
