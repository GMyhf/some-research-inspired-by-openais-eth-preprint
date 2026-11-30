import Paper7.NormalBarrierSparseWalshCITapeVectorTickets
import Paper7.NormalBarrierSparseWalshCITapeKeyedSums

/-! Summing the physically emitted vector transactions packs all
masked observations of one seed and bin into one short row. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.VectorRows
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation
open MainUniform MainUniform.Numbers TapeSeed MomentRows

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

structure Bank (t:ℕ) where
  p:Origin
  order:List (Loc p t)
  val:Loc p t→ℤ
  unique:order.Nodup
  full:∀a,a∈order
def Bank.source {t:ℕ} (b:Bank t):=b.p.source
def Bank.rows {t:ℕ} (b:Bank t):=b.order.map (fun a=>(⟨b.p,a,b.val a⟩:Input t))
def Bank.file {t:ℕ} (b:Bank t):=Scratch.Map.records (b.order.map (fun a=>record a (b.val a)))
def observed (p:Origin) (t:ℕ):Bank t:=⟨p,MomentRows.order p t,locVal,distinct p t,MomentRows.full p t⟩
theorem observed_file (p:Origin) (t:ℕ):(observed p t).file=bank p t:=rfl

theorem bucket_injective (p:Origin) (t:ℕ):Function.Injective (@bucket p t) := by
  rintro ⟨s,i⟩ ⟨j,b⟩ eq_
  have h:=PermissionBridgeOrdinary.pair_injective (PermissionBridgeOrdinary.pair_injective eq_).2
  have se:s=j:=cell_injective _ _ _ h.1
  subst j
  have tags:addr p s (clear p) i=addr p s (clear p) b:=by unfold addr key;rw [h.2]
  rw [show i=b from ((identify ..).mp tags).2.2]
def binCode (p:Origin) (t:ℕ):KeyedSums.Code (Bin p t):=⟨bucket,width p t,size,bucket_injective p t⟩
def Bank.tr {t:ℕ} (b:Bank t):List (Bin b.p t×ℤ):=
  b.order.map (fun a=>(group a,(VectorDigits.piece (R b.p t) a.2.1.val (b.val a):ℤ)))
def Bank.keys {t:ℕ} (b:Bank t):=KeyedSums.keys (binCode b.p t) b.tr
def Bank.vector {t:ℕ} (b:Bank t) (q:Bin b.p t) (f:Fin (masks b.p)):=b.val (lift_ q f)
def vectorRow {p:Origin} {t:ℕ} (q:Bin p t) (v:Fin (masks p)→ℤ):=Files.pair (bucket q) (VectorDigits.data_ (R p t) v)
def Bank.output {t:ℕ} (b:Bank t):=Scratch.Map.records (b.keys.map (fun q=>vectorRow q (b.vector q)))

theorem keys_unique {t:ℕ} (b:Bank t):b.keys.Nodup:=KeyedSums.unique ..
theorem keys_full {t:ℕ} (b:Bank t) (q:Bin b.p t):q∈b.keys := by
  apply (KeyedSums.occurs _ _ _).2;rw [Bank.tr,List.map_map]
  exact List.mem_map.mpr ⟨lift_ q (clear b.p),b.full _,rfl⟩
theorem complete {t:ℕ} (b:Bank t):b.order.toFinset=Finset.univ:=by ext a;simp [b.full]

theorem sum_ {t:ℕ} (b:Bank t) (q:Bin b.p t):
    KeyedSums.sum_ q b.tr=(VectorDigits.pack (R b.p t) (b.vector q):ℤ) := by
  let F:=fun a:Loc b.p t=>if a.1=q.1 then (if a.2.2=q.2 then (VectorDigits.piece (R b.p t) a.2.1.val (b.val a):ℤ) else 0) else 0
  have step (a:Loc b.p t):(if group a=q then (VectorDigits.piece (R b.p t) a.2.1.val (b.val a):ℤ) else 0)=F a:=by
    rcases q with ⟨j,i⟩;rcases a with ⟨s,f,h⟩
    by_cases se:s=j <;>by_cases bi:h=i <;>simp [F,group,se,bi]
  rw [KeyedSums.sum_,Bank.tr,List.map_map]
  trans (b.order.map F).sum
  · apply congrArg List.sum;apply List.map_congr_left;intro a _;exact step a
  rw [←List.sum_toFinset _ b.unique,complete,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [VectorDigits.pack,Nat.cast_sum,Bank.vector,lift_]

theorem out_ {t:ℕ} (b:Bank t):SignedGroup.result (slots b.p t) (width b.p t) (KeyedSums.entries (binCode b.p t) b.tr)=b.output := by
  change SignedGroup.result _ (binCode b.p t).width (KeyedSums.entries (binCode b.p t) b.tr)=_
  rw [KeyedSums.output];apply congrArg Scratch.Map.records;apply List.map_congr_left;intro q _
  rw [sum_];change Files.pair (bucket q) (SignedGroup.word ((masks b.p)*(R b.p t)) _)=_
  rw [VectorDigits.encode_pack];rfl

theorem nonempty {t:ℕ} (b:Bank t):b.order≠[] := by
  intro h
  have ex:=b.full ((⟨0,Nat.two_pow_pos _⟩,clear b.p,⟨0,Nat.two_pow_pos _⟩):Loc b.p t)
  rw [h] at ex;exact List.not_mem_nil ex
theorem sent {t:ℕ} (b:Bank t):MapRows.result (emit t) b.rows=SignedGroup.source (slots b.p t) (width b.p t) (KeyedSums.entries (binCode b.p t) b.tr) := by
  have header:b.rows.head?.elim [] (emit t).header=Scratch.Map.record (tally (width b.p t)):=by
    unfold Bank.rows;cases h:b.order with
    | nil=>exact (nonempty b h).elim
    | cons a l=>rfl
  rw [MapRows.result,header];unfold SignedGroup.source TapeFold.file RecordScan.file
  apply congrArg (List.append _)
  simp only [Bank.rows,List.flatMap_map,Scratch.Map.records,KeyedSums.entries,Bank.tr,List.map_map,List.flatMap_map]
  rfl
theorem input {t:ℕ} (b:Bank t):MapRows.file (emit t) b.rows=b.file:=by
  simp only [MapRows.file,Bank.rows,Bank.file,List.map_map];rfl

end Paper7.NormalBarrier.SparseWalshCI.VectorRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.VectorRows.sum_
#print axioms Paper7.NormalBarrier.SparseWalshCI.VectorRows.out_

