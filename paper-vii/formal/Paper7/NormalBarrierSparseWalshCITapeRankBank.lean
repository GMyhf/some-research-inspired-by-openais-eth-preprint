import Paper7.NormalBarrierSparseWalshCITapeRankTickets
import Paper7.NormalBarrierSparseWalshCITapeRankLayout
import Paper7.NormalBarrierSparseWalshCITapeVectorMachine

/-! Sorting and saturating the bin tickets produces the first 2k
stable magnitude-ranked bins of every seed, including ties, zero
observations and caps larger than the number of bins. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.RankRow
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation
open QuadraticVerifier QuotientRecovery MainUniform MainUniform.Numbers TapeSeed MomentRows VectorRows GuessRow

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
structure Case (t:ℕ) where
  b:VectorRows.Bank t
  fit:∀q f,((b.vector q f).natAbs)<2^(K b.p t)
abbrev Case.origin {t:ℕ} (c:Case t):=c.b.p
def Case.source {t:ℕ} (c:Case t):=c.origin.source
def Case.job {t:ℕ} (c:Case t) (q:Bin c.origin t):Job t:=⟨c.origin,q,c.b.vector q,c.fit q⟩
def Case.jobs {t:ℕ} (c:Case t):=c.b.keys.map c.job
def Case.weight {t:ℕ} (c:Case t) (q:Bin c.origin t):=(whole (c.job q)).natAbs
def Case.ticket {t:ℕ} (c:Case t) (q:Bin c.origin t):=TypedSort.ticket (sortkey∘c.job) ((Quota.file∘keptRow)∘c.job) q
def Case.pending {t:ℕ} (c:Case t):=TapeFold.file TapeSort.setup (span c.origin t) (c.b.keys.map c.ticket)
def Case.groups {t:ℕ} (c:Case t):=(List.finRange (seeds c.origin t)).map (fun j=>
  (⟨label c.origin t j,BinaryCap.W c.origin t,⟨2*c.origin.k,BinaryCap.small c.origin t⟩,
    (RankLayout.row c.weight j).map (fun i=>payload (c.job (j,i)))⟩:Quota.Group))
def Case.ordered {t:ℕ} (c:Case t):=c.groups.flatMap Quota.Group.rows
def Case.picks {t:ℕ} (c:Case t):=(List.finRange (seeds c.origin t)).flatMap (fun j=>
  ((RankLayout.row c.weight j).take (2*c.origin.k)).map (fun i=>c.job (j,i)))
def Case.answer {t:ℕ} (c:Case t):=Scratch.Map.records (c.picks.map payload)

theorem numeric {t:ℕ} (c:Case t) (q:Bin c.origin t):
    TypedSort.value (span c.origin t) (sortkey (c.job q))=
    RankLayout.number (2^(R c.origin t)) (2^(c.origin.B t+1)) c.weight q := by
  let p:=c.origin;let a:=c.job q;let B:=p.B t+1;let w:=R p t;let d:=p.degree t
  let v:=reverseMag a
  have bin:q.2.val<2^B:=q.2.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have rev:v<2^w:=by
    change (2^w-1)-(whole a).natAbs<2^w;have h:=Nat.two_pow_pos w;omega
  have sid:q.1.val<2^d:=q.1.isLt
  let mid:=2^w*q.1.val+v
  have m:mid<2^(w+d):=RankNumbers.combined _ _ _ _ rev sid
  have hv:2^B*mid+q.2.val<2^(B+(w+d)):=RankNumbers.combined _ _ _ _ bin m
  change TypedSort.value (B+(w+d)) (BitStream.low B q.2.val []++(BitStream.low w v []++BitStream.low d q.1.val []))=_
  rw [←RankNumbers.low_join w d v q.1.val rev,←RankNumbers.low_join B (w+d) q.2.val mid bin,TypedSort.numeric,Nat.mod_eq_of_lt hv]
  change 2^B*(2^w*q.1.val+v)+q.2.val=q.1.val*(2^w*2^B)+(v*2^B+q.2.val)
  ring

theorem order_ {t:ℕ} (c:Case t):TypedSort.order (sortkey∘c.job) c.b.keys (span c.origin t)=RankLayout.sequence c.weight := by
  apply RankLayout.exact_ (M:=2^(R c.origin t)) (B:=2^(c.origin.B t+1)) (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  · intro a;have le_:=mag_fits (c.job a);have pos:=Nat.two_pow_pos (R c.origin t)
    change c.weight a≤2^(R c.origin t)-1 at le_;omega
  · exact numeric c
  · exact keys_unique c.b
  · exact keys_full c.b

theorem source {t:ℕ} (c:Case t):MapRows.file (setup t) c.jobs=c.b.output:=by
  simp only [MapRows.file,Case.jobs,Bank.output,List.map_map];rfl
theorem sent {t:ℕ} (c:Case t):MapRows.result (setup t) c.jobs=c.pending := by
  have non:c.b.keys≠[]:=by intro h;have m:=keys_full c.b (⟨0,Nat.two_pow_pos _⟩,⟨0,Nat.two_pow_pos _⟩);rw [h] at m;exact List.not_mem_nil m
  have hdr:c.jobs.head?.elim [] (setup t).header=Scratch.Map.record (tally (span c.origin t)):=by
    unfold Case.jobs;cases h:c.b.keys with | nil=>exact (non h).elim | cons q qs=>rfl
  rw [MapRows.result,hdr,Case.pending,TapeFold.file,RecordScan.file];apply congrArg (List.append _)
  simp only [Case.jobs,List.flatMap_map,Scratch.Map.records];rfl
theorem sorted {t:ℕ} (c:Case t):TapeSort.output (span c.origin t) (c.b.keys.map c.ticket)=Quota.source c.ordered := by
  change TapeSort.output _ (c.b.keys.map (TypedSort.ticket (sortkey∘c.job) ((Quota.file∘keptRow)∘c.job)))=_
  rw [TypedSort.output,order_];apply congrArg Scratch.Map.records
  simp only [Case.ordered,Case.groups,List.flatMap_map,List.map_flatMap,RankLayout.sequence,Quota.Group.rows,Quota.block,
    List.map_map,Function.comp_def];rfl

theorem label_injective (p:Origin) (t:ℕ):Function.Injective (label p t):=by
  intro i j h;exact cell_injective _ _ _ (PermissionBridgeOrdinary.pair_injective h).2
theorem quota {t:ℕ} (c:Case t):Quota.result c.ordered=c.answer:=by
  have unique:(c.groups.map Quota.Group.key).Nodup:=by
    change (List.map _ ((List.finRange _).map _)).Nodup;rw [List.map_map];exact (List.nodup_finRange _).map (label_injective c.origin t)
  rw [Quota.result,Case.ordered,Quota.started c.groups unique,Case.answer]
  apply congrArg Scratch.Map.records
  simp only [Case.groups,Case.picks,List.flatMap_map,List.map_flatMap,Quota.Group.selected,List.map_take,List.map_map,Function.comp_def]

end Paper7.NormalBarrier.SparseWalshCI.RankRow
#print axioms Paper7.NormalBarrier.SparseWalshCI.RankRow.order_
#print axioms Paper7.NormalBarrier.SparseWalshCI.RankRow.quota

