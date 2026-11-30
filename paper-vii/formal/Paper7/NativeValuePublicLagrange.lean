import Paper7.NativeValueFullSample
import Paper7.NativeDfsHistoryHermite

/-! At a supplied actual mesh point all ordinates are requested in one
batch. The original polynomial-time Lagrange word program then writes
every retained Taylor coefficient at that point's nominal precision. -/
noncomputable section
namespace Paper7.NativeValueOracle.PublicLagrange
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
attribute [local irreducible] PermissionModulusLift.lifted Prints Computes OneRound Relative
set_option maxHeartbeats 900000
abbrev At:=(b:Level)×b.z.points
abbrev N (p:At):=(p.1.q p.2).N
abbrev Ord:=Σp:At,Fin (N p)
def q (v:Ord):ModeSample.At:=⟨v.1.1,v.1.2,v.2⟩
def raw (p:At):Files.Word:=pair p.1.z.rootDims (p.1.q p.2).node.file
def sampled (p:At):Sampled:=p.1.mesh.sampled p.1.values p.2
def flat (p:At):Files.Word:=(List.finRange (N p)).flatMap (fun j=>ModeSample.word (q ⟨p,j⟩))
def result (p:At):Files.Word:=(sampled p).result

theorem count_:Prints raw (fun p=>tally (N p)):=(copy raw).second.then_ ((NodePoint.field 8).reindex (fun p:At=>(p.1.q p.2).node))
theorem spelling (p:At):flat p=(sampled p).data:=by
  unfold flat Sampled.data samples NativeDfsLagrange.vectors
  rw [←List.map_coe_finRange,List.flatMap_map];rfl
theorem exact_polynomial (p:At):(sampled p).P=(NativeShadow.localPoly p.1.F p.2).map (p.1.φ p.2):=p.1.chart p.2

variable {α:Type} (asked:α→At)
abbrev size_ (a:α):=N (asked a)
abbrev Requests:=Σa,Fin (size_ asked a)
def query (v:Requests asked):ModeSample.At:=q ⟨asked v.1,v.2⟩
def file (a:α):Files.Word:=raw (asked a)
def output (a:α):Files.Word:=result (asked a)
abbrev Sources:=Archived.OriginalComputes (Mask.read_ (ModeMasks.site (ModePool.jobs (ModeSample.liveAt (query asked)))))

theorem ordinates {F:Input→ℕ} (op:OneRound (CountBits.oracle F) (ModeSample.file (query asked)) (ModeSample.value (query asked))):
    OneRound (CountBits.oracle F) (file asked) (fun a=>(sampled (asked a)).data):=
  (OneRound.many (file asked) (size_ asked) (fun a j=>ModeSample.word (query asked ⟨a,j⟩)) (count_.reindex asked) op).congr (fun a=>spelling (asked a))

theorem original (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Sources asked):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧ Relative (CountBits.oracle F) (file asked) (output asked):=by
  obtain ⟨F,member,op⟩:=ModeSample.original (query asked) O std roots
  exact ⟨F,member,(ordinates asked op).public_suffix F (copy (file asked)).second (Sampled.lagrange.reindex (fun a=>sampled (asked a))).computes⟩

theorem ordinary (hyp:CountsInFP) (roots:Sources asked):Prints (file asked) (output asked):=by
  have all_:=ChoiceGrid.collect (file asked) (size_ asked) (fun a j=>ModeSample.word (query asked ⟨a,j⟩)) (count_.reindex asked)
    (ModeSample.ordinary (query asked) hyp roots)
  exact ((copy (file asked)).second.both (all_.congr (fun a=>spelling (asked a)))).then_ (Sampled.lagrange.reindex (fun a=>sampled (asked a)))

end Paper7.NativeValueOracle.PublicLagrange
#print axioms Paper7.NativeValueOracle.PublicLagrange.ordinary
#print axioms Paper7.NativeValueOracle.PublicLagrange.exact_polynomial
