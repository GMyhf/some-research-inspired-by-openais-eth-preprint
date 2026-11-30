import Paper7.NormalBarrierSparseWalshCITapeMomentCoordinates
import Paper7.NormalBarrierSparseWalshCITapeMapStage

/-! The signed normalization pass actually reads each grouped file
row and drops its low bits with an ordinary machine. Its result
contains precisely the original circuit's exact CI measurements. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.MomentRows
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open MainUniform MainUniform.Numbers TapeSeed

set_option maxRecDepth 9000
set_option maxHeartbeats 1600000

structure Input (t:ℕ) where
  p:Origin
  a:Loc p t
  z:ℤ
def before {t:ℕ} (r:Input t):=Files.pair (locKey r.a) (SignedGroup.word (W r.p t) r.z)
def record {p:Origin} {t:ℕ} (a:Loc p t) (z:ℤ):=Files.pair (locKey a) (SignedGroup.word (R p t) z)
def normal (t:ℕ):MapRows.Spec (Input t):=
  ⟨before,fun _=>[],fun r=>Scratch.Map.record (record r.a (r.z/(2:ℤ)^(r.p.B t+1)))⟩
def toInput {p:Origin} {t:ℕ} (x:Row p t):Input t:=⟨p,address x,x.val.2⟩
def rows (p:Origin) (t:ℕ):=(mergedRows p t).attach.map (@toInput p t)
def bank (p:Origin) (t:ℕ):=Scratch.Map.records ((order p t).map (fun a=>record a (locVal a)))

theorem R_ {α:Type} {src:α→Word} {p:α→Origin} (t:ℕ) (held:Computes src (Origin.source∘p)):N src (fun x=>R (p x) t) :=
  plus (plus (mul (const src 3) (held.then_ (padded_.reindex p))) (held.then_ ((degree_ t).reindex p))) (const src 8)

theorem head (t:ℕ) (tp:0<t):Computes (@before t) (normal t).emit := by
  let src:=@before t;let p:=@Input.p t
  have data:Computes src src:=(copy src).computes
  have key:Computes src (fun r=>locKey r.a):=data.first
  have held:Computes src (Origin.source∘p):=key.first
  have lo:=plus (held.then_ ((B_ t tp).reindex p)) (const src 1)
  have unscaled:Words.Out src (fun r=>(r.p.B t+1)+R r.p t) Input.z:=data.second
  exact TapeGroup.boxed (key.both (SignedTape.divPow lo (R_ t held) unscaled))

theorem before_eq (p:Origin) (t:ℕ):MapRows.file (normal t) (rows p t)=merged p t := by
  unfold MapRows.file rows merged SignedGroup.result
  apply congrArg Scratch.Map.records
  simp only [List.map_map]
  trans (mergedRows p t).attach.map (fun x=>TapeGroup.bytes (SignedGroup.wire (W p t) x.val))
  · apply List.map_congr_left;intro r _
    change Files.pair (locKey (address r)) _=Files.pair r.val.1 _;rw [address_key];rfl
  · exact List.attach_map_val (l:=mergedRows p t) (f:=fun x=>TapeGroup.bytes (SignedGroup.wire (W p t) x))

theorem after_eq (p:Origin) (t:ℕ):MapRows.result (normal t) (rows p t)=bank p t := by
  have nohead:(rows p t).head?.elim [] (normal t).header=[]:=by cases (rows p t).head? <;> rfl
  rw [MapRows.result,nohead,List.nil_append]
  simp only [rows,bank,order,Scratch.Map.records,List.flatMap_def,List.map_map]
  apply congrArg List.flatten;apply List.map_congr_left;intro r _
  change Scratch.Map.record (record (address r) (r.val.2/(2:ℤ)^(p.B t+1)))=_
  rw [address_value];rfl

theorem normalized (t:ℕ) (tp:0<t):LinearPipeline.Stage Origin.source (fun p=>merged p t) (fun p=>bank p t) := by
  let src:=Origin.source
  have own:Computes src (Origin.source∘id):=(copy src).computes
  obtain ⟨_,_,_,w,k⟩:=dims t tp own
  have cost:N src (fun p=>2*keyWidth p t+W p t+1):=plus (plus (mul (const src 2) k) w) (const src 1)
  have fit (p:Origin) (r:Input t) (h:r∈rows p t):((normal t).row r).length≤2*keyWidth p t+W p t+1:=by
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp h
    change (Files.pair (locKey (address a)) (SignedGroup.word (W p t) a.val.2)).length≤_
    rw [NativeDfsLeaf.Product.pair_size,locKey,addr,key_size]
    simp only [SignedGroup.word,encode_length];omega
  have run:=LinearPipeline.mapStage src (normal t) (fun p=>rows p t) _ (constant _ []).computes (head t tp) cost fit
  simpa only [before_eq,after_eq] using run

theorem physical_bank (t:ℕ) (tp:0<t):LinearPipeline.Fast Origin.source (fun p=>bank p t) (fun p=>2^(p.B t)):=
  LinearPipeline.compose (fun _=>Nat.two_pow_pos _) (merged_source t tp) (normalized t tp)

end Paper7.NormalBarrier.SparseWalshCI.MomentRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.MomentRows.physical_bank

