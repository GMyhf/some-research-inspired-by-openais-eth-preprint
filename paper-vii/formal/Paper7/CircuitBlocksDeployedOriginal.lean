import Paper7.CircuitBlocksDeployedEntries
import Paper7.CircuitBlocksDeployedDegree
/-! D3 on the original bare gate/ownership file. All D2 calls and
vertex-entry calls are physical runs. The degree and hidden-input
parameters are measures of these same records. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment
open Source Monomial Monomial.SourceGraph NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] NativeNetwork.contraction NativeIntegerMonomial.contraction FileCall.Returns Files.Prints

def Partition.outputFile (x:Partition):=NativeCRTIntegerFile.file x.budget (x.count:ℤ)
noncomputable def Partition.charge (x:Partition):=CircuitBlocks.fee x.M (degree x.data)

theorem original:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∃C:ℝ,0≤C ∧ ∀x:Partition,
    let P:=A*(x.main+1)^e
    ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(2:ℝ)^x.height)*(2:ℝ)^(C*x.charge) ∧
      FileCall.Returns D o (Fields.word x.original) (Fields.word x.outputFile) t P:=by
  obtain ⟨L,l,H,h,entries_⟩:=all_entries
  obtain ⟨V,r,G,g,c,C,hC,contract⟩:=signed_clock timed_roots L l
  obtain ⟨D,o,K,k,start⟩:=forward full_request V r
  obtain ⟨B,b,size_⟩:=source_size
  let size:=fun n:ℕ=>B*(n+1)^b
  let front:=fun n:ℕ=>K*(size n+1)^k
  let core:=fun n:ℕ=>G*(size n+(n+2)+1)^g
  let leaf:=fun n:ℕ=>H*(n+1)^h
  have fee:PolyBound (fun n=>front n+1+core n*(1+leaf n)+core n+c*leaf n):=by
    dsimp only [front,core,leaf,size];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee;refine ⟨D,o,A,e,C,hC,?_⟩;intro x
  let n:=x.main;let W:=leaf n;let z:=2^x.height;let F:ℝ:=(2:ℝ)^(C*x.charge)
  have bound:(NativeNetwork.contraction (network x.data (entries x.sign x.mag))).natAbs≤2^x.budget:=by
    rw [accepted];exact (count_bound x).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  obtain ⟨t,ht,run_⟩:=contract x.budget x.data x.original x.sign x.mag (x.w+2) (z*W) W bound (fun q _ hp _=>entries_ x q hp)
  rw [accepted] at run_
  have typed:FileCall.Returns V r (Fields.word x.request) (Fields.word x.outputFile) t (G*(x.request.length+(x.w+2)+1)^g+c*W):=run_
  obtain ⟨u,hu,done_⟩:=start x (Fields.word x.outputFile) t _ typed
  let prep:=K*(x.original.length+1)^k;let inner:=G*(x.request.length+(x.w+2)+1)^g;let P:=A*(n+1)^e
  have width:x.w≤n:=by change x.w≤x.S+x.w+x.I;omega
  have sb:x.original.length+x.request.length≤size n:=size_ x
  have fc:prep≤front n:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) k)
  have ic:inner≤core n:=Nat.mul_le_mul_left G (Nat.pow_le_pow_left (by omega) g)
  have priced:front n+1+core n*(1+W)+core n+c*W≤P:=pay n
  have space_:max prep (inner+c*W)≤P:=by omega
  have work:prep+1+inner*(1+W)≤P:=by have mon:=Nat.mul_le_mul_right (1+W) ic;omega
  have F1:1≤F:=Real.one_le_rpow (by norm_num) (mul_nonneg hC (CircuitBlocks.fee_nonneg ..))
  have F0:0≤F:=by linarith
  have unit (v:ℕ):(v:ℝ)≤(v:ℝ)*(1+(z:ℝ))*F:=by
    have s:1≤1+(z:ℝ):=le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) s).trans (le_mul_of_one_le_right (by positivity) F1)
  have actual:(t:ℝ)≤(inner:ℝ)*(1+(z:ℝ)*(W:ℝ))*F:=by
    change (t:ℝ)≤(inner:ℝ)*(1+((z*W:ℕ):ℝ))*F at ht
    rwa [Nat.cast_mul z W] at ht
  have expand:(t:ℝ)≤((inner*(1+W):ℕ):ℝ)*(1+(z:ℝ))*F:=by
    apply actual.trans;apply mul_le_mul_of_nonneg_right _ F0
    push_cast
    have s:(1+(z:ℝ)*(W:ℝ))≤(1+(W:ℝ))*(1+(z:ℝ)):=by nlinarith only [(Nat.cast_nonneg z : (0:ℝ)≤z),(Nat.cast_nonneg W : (0:ℝ)≤W)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left s (Nat.cast_nonneg inner)
  have clk:u≤prep+1+t:=hu
  have cost:(u:ℝ)≤(P:ℝ)*(1+(z:ℝ))*F:=calc
    (u:ℝ)≤((prep+1:ℕ):ℝ)+(t:ℝ):=by exact_mod_cast clk
    _≤((prep+1:ℕ):ℝ)*(1+(z:ℝ))*F+((inner*(1+W):ℕ):ℝ)*(1+(z:ℝ))*F:=add_le_add (unit _) expand
    _=((prep+1+inner*(1+W):ℕ):ℝ)*(1+(z:ℝ))*F:=by push_cast;ring
    _≤(P:ℝ)*(1+(z:ℝ))*F:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr work) (by positivity)) F0
  have exp:(z:ℝ)=(2:ℝ)^x.height:=by dsimp only [z];norm_cast
  refine ⟨u,?_,space_mono done_ space_⟩
  rw [exp] at cost;exact cost

theorem charged_partition (D:Decider) (o:Fin D.k):∃Z:Decider,∃r:Fin Z.k,∃A e:ℕ,∃C:ℝ,0≤C ∧ ∀(x:Partition) (raw:Input) (K W:ℕ),
    FileCall.Returns D o raw (Fields.word x.original) K W →
    let P:=A*(x.main+1)^e
    ∃t:ℕ,(t:ℝ)≤K+1+(P:ℝ)*(1+(2:ℝ)^x.height)*(2:ℝ)^(C*x.charge) ∧
      FileCall.Returns Z r raw (Fields.word x.outputFile) t (max W P):=by
  obtain ⟨V,v,A,e,C,hC,count⟩:=original
  refine ⟨call D o V,Preparation.slot o v,A,e,C,hC,?_⟩;intro x raw K W create
  obtain ⟨t,ht,ok⟩:=count x;obtain ⟨u,hu,ran⟩:=FileCall.executed D o V v _ _ _ _ _ _ _ create ok
  exact ⟨u,(by exact_mod_cast hu:(u:ℝ)≤K+1+t)|>.trans (add_le_add_left ht _),ran⟩

end Paper7.CircuitBlocks.Boundary.Deployment
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.original
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.charged_partition
