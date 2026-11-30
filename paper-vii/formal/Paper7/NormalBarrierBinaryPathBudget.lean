import Paper7.NormalBarrierBinaryPathRequests
/-! The complete public seed consists of the actual independent binary
coordinates. The symbol written at each new address is computed by one
fixed ordinary machine. Its bit time and space are polynomial in the
original instance size plus the number of witness positions. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath
open LiteralBasis StatePath QuadraticVerifier BinaryModulus QuotientRecovery.BinaryBasis
open RankReduction.Tape (bit)
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints Computes
structure Public where
  w:ℕ
  coins:Coins w
def Public.seed (a:Public):=fair a.w a.coins
def Public.raw (a:Public):=pair (tally a.w) (pair (OwnedTemplateFiles.table (fun i=>List.ofFn (a.coins.1 i)))
  (List.ofFn a.coins.2))
def Public.cached (a:Public):=pair (RawTape.bits (FieldModulus.coefficients (n a.w))) a.raw
theorem Public.prepare:Prints Public.raw Public.cached:=
  ((copy Public.raw).first.then_ (modulusBytes.reindex Public.w)).both (copy Public.raw)
theorem Public.weight (a:Public) (i:Fin a.w):RawTape.bits (word a.w (a.seed.1 i))=List.ofFn (a.coins.1 i):=by
  change List.ofFn (fun j=>bit (entry (packed ((chart _).symm ((chart _) (fun k=>SelectedIndex.bitEquiv (a.coins.1 i k))))) j))=_
  simp only [LinearEquiv.symm_apply_apply,entry_packed]
  apply congrArg List.ofFn;funext j;exact SelectedIndex.bitEquiv.symm_apply_apply _
theorem Public.functionWord (a:Public):List.ofFn (fun i=>bit (a.seed.2 i))=List.ofFn a.coins.2:=by
  apply congrArg List.ofFn;funext i;exact SelectedIndex.bitEquiv.symm_apply_apply _
theorem weights_length {w e:ℕ} (s:Fin w→Fin e→Bool):
    (OwnedTemplateFiles.table (fun i=>List.ofFn (s i))).length=w*(2*e+1):=by
  rw [OwnedTemplateFiles.table,Addresses.frame_length]
  simp only [List.map_ofFn,Function.comp_def,List.length_ofFn,List.ofFn_const,List.sum_replicate,smul_eq_mul]
  ring
theorem Public.bytes (a:Public):a.cached.length=2*degree a.w+(2*a.w+1)+(2*(a.w*(2*degree a.w+1))+degree a.w+1)+1:=by
  simp only [Public.cached,Public.raw,NativeDfsLeaf.Product.pair_size,RawTape.bits_length,weights_length,List.length_ofFn,
    tally,List.length_replicate,width]
  omega
theorem degree_linear (w:ℕ):degree w≤4*(w+1):=
  (Nat.le_of_lt Nat.lt_two_pow_self).trans (field_candidate_space w)
theorem Block.weightSize (a:Block):a.weights.length=a.w*(2*degree a.w+1):=by
  unfold Block.weights
  change (OwnedTemplateFiles.table (fun i=>List.ofFn (fun j=>bit (entry (word a.w (a.z i)) j)))).length=_
  rw [weights_length,width]
theorem Block.bytes (a:Block):a.prepared.length+1≤100*(a.w+2)^2:=by
  have dim:=degree_linear a.w
  have b:=linear_width a.w
  have local_:=extent a.j
  have jcap:=a.j.isLt.trans_le (Nat.add_le_add_right (Nat.div_le_self a.w (bundleBits a.w)) 1)
  have bank:a.w*(2*degree a.w+1)≤a.w*(2*(4*(a.w+1))+1):=Nat.mul_le_mul_left _ (by omega)
  simp only [Block.prepared,Block.source,NativeDfsLeaf.Product.pair_size,Block.weightSize,Block.localBits,
    RawTape.bits_length,tally,List.length_replicate,List.length_ofFn,width]
  nlinarith only [local_,b,dim,jcap,bank,Nat.zero_le a.w]
def addedWidth:Added→ℕ:=Sum.elim (fun _=>0) (Sum.elim Block.w (Sum.elim StartPoint.w (Sum.elim EndPoint.w (fun _=>0))))
theorem address_size (a:Added):(addedSource a).length+1≤200*(addedWidth a+2)^2:=by
  rcases a with tap|block|start|finish|eq_
  · cases tap;decide +revert
  · change (pair [true] (pair [false] block.prepared)).length+1≤_
    simp only [NativeDfsLeaf.Product.pair_size,List.length_cons,List.length_nil]
    change _≤200*(block.w+2)^2
    have h:=block.bytes
    have pos:0<(block.w+2)^2:=by positivity
    omega
  · have h:=linear_width start.w
    change (pair [true] (pair [true] (pair [false] start.source))).length+1≤200*(start.w+2)^2
    simp only [StartPoint.source,NativeDfsLeaf.Product.pair_size,List.length_ofFn,List.length_cons,List.length_nil,tally,List.length_replicate]
    nlinarith only [h,Nat.zero_le start.w]
  · have h:=linear_width finish.w;have d:=degree_linear finish.w
    change (pair [true] (pair [true] (pair [true] (pair [false] finish.source)))).length+1≤200*(finish.w+2)^2
    simp only [EndPoint.source,NativeDfsLeaf.Product.pair_size,List.length_ofFn,List.length_cons,List.length_nil,tally,List.length_replicate]
    nlinarith only [h,d,Nat.zero_le finish.w]
  · rcases eq_ with ⟨x,y⟩;cases x <;>cases y <;>decide

theorem original_clock:
    ∃D:Decider,∃o:Fin D.k,∃C d:ℕ,∀a:Added,∀S:ℕ,
      let P:=C*(S+addedWidth a+1)^d
      ∃t≤P,FileCall.Returns D o (Fields.word (addedSource a)) (Fields.word (addedResult a)) t P:=by
  have mach:=addedFile.computes;unfold Computes at mach
  obtain ⟨D,o,A,b,run⟩:=mach
  have poly:PolyBound (fun n:ℕ=>A*(200*(n+2)^2)^b):=
    (PolyBound.constant A).mul (((PolyBound.constant 200).mul ((PolyBound.identity.add (PolyBound.constant 2)).pow 2)).pow b)
  obtain ⟨C,d,final⟩:=poly
  refine ⟨D,o,C,d,?_⟩;intro a S
  have c:200*(addedWidth a+2)^2≤200*((S+addedWidth a)+2)^2:=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have cap:A*((addedSource a).length+1)^b≤C*(S+addedWidth a+1)^d:=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((address_size a).trans c) _)).trans (final _)
  obtain ⟨t,ht,ret⟩:=run a
  exact ⟨t,ht.trans cap,space_mono ret cap⟩
end Paper7.NormalBarrier.BinaryPath
#print axioms Paper7.NormalBarrier.BinaryPath.Public.prepare
#print axioms Paper7.NormalBarrier.BinaryPath.original_clock
