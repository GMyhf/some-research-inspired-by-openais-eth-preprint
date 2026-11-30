import Paper7.CircuitBlocksSparseCSPEntries
import Paper7.CircuitBlocksSparseCSPLimits

/-! Complete source-facing ordinary machine for sparse high-arity CSPs.
The quoted ordinary local cost enters once per tensor access. -/
noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP
open Boundary Boundary.Source Boundary.Deployment Boundary.Monomial Boundary.Monomial.SourceGraph
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Files.Prints FileCall.Returns NativeNetwork.contraction NativeIntegerMonomial.contraction

def Problem.output (p:Problem):=NativeCRTIntegerFile.file p.x.partition.budget (p.x.count p.eval:ℤ)
def Problem.size (p:Problem):=p.source.length+p.x.w

theorem description (p:Problem) : p.given.main≤4*p.size := by
  let x:=p.x.partition
  have raw:x.S≤x.original.length:=by
    simp only [Partition.original,Emit.bare,Source.sourceFile,List.length_append,Partition.S];omega
  have full:p.source.length=2*x.original.length+p.archive.length+1:=NativeDfsLeaf.Product.pair_size ..
  have g:=gate_count x
  have occurs:p.x.I≤x.g:=by change p.x.I≤p.x.I+(p.x.v+1);omega
  have bound:=interface_bound p.x
  change x.I≤2*p.x.I at bound
  change x.S+x.w+x.I+p.archive.length≤4*(p.source.length+x.w)
  omega

theorem measured_machine (L:Decider) (l:Fin L.k):
    ∃D:Decider,∃o:Fin D.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧ ∀(p:Problem) (T W:ℕ),Evaluates p L l T W→
      let P:=A*(p.given.main+1)^e
      ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*(2:ℝ)^(C*p.x.partition.charge) ∧
        FileCall.Returns D o (Fields.word p.source) (Fields.word p.output) t (P+c*W) := by
  obtain ⟨Q,q,H,h,locals⟩:=all_entries L l
  obtain ⟨V,r,G,g,c,C,C0,contract⟩:=signed_clock timed_roots Q q
  obtain ⟨D,o,K,k,start⟩:=forward (Hybrid.full_request.reindex Problem.given) V r
  obtain ⟨B,b,sz⟩:=Hybrid.source_size
  let size:=fun n:ℕ=>B*(n+1)^b
  let prep:=fun n:ℕ=>K*(size n+1)^k
  let inner:=fun n:ℕ=>G*(size n+3+1)^g
  let leaf:=fun n:ℕ=>H*(n+1)^h
  have pays:PolyBound (fun n=>prep n+1+inner n*(leaf n+1)+c*leaf n):=by
    dsimp only [prep,inner,leaf,size]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,e,fee⟩:=pays
  refine ⟨D,o,A,e,c,C,C0,?_⟩
  intro p T W correct
  let x:=p.x.partition
  let n:=p.given.main
  let LP:=leaf n
  let R:=G*(p.given.request.length+3+1)^g
  let H0:=K*(p.source.length+1)^k
  let P:=A*(n+1)^e
  let F:ℝ:=(2:ℝ)^(C*x.charge)
  let factor:ℝ:=(1+(T:ℝ))*F
  have result:(NativeNetwork.contraction (network x.data (entries x.sign (p.x.mag p.eval)))).natAbs≤2^x.budget:=by
    rw [numbered_count];exact (count_bound p.x p.eval).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  obtain ⟨t,ht,run⟩:=contract x.budget x.data p.source x.sign (p.x.mag p.eval) 3 (LP+T) (LP+W) result
    (fun q _ prime _=>locals p T W correct q prime)
  rw [numbered_count] at run
  obtain ⟨u,hu,done⟩:=start p (Fields.word p.output) t (R+c*(LP+W)) run
  have shape:p.source.length+p.given.request.length≤size n:=sz p.given
  have f:H0≤prep n:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have g0:R ≤ inner n:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have total:H0+1+R*(LP+1)+c*LP≤P:=by
    have got:=fee n
    have grow:=Nat.mul_le_mul_right (LP+1) g0
    change prep n+1+inner n*(LP+1)+c*LP≤P at got
    omega
  have F1:1≤F:=Real.one_le_rpow (by norm_num) (mul_nonneg C0 (CircuitBlocks.fee_nonneg ..))
  have factor1:1≤factor:=(le_add_of_nonneg_right (Nat.cast_nonneg T)).trans (le_mul_of_one_le_right (by positivity : 0≤1+(T:ℝ)) F1)
  have outCost:(t:ℝ)≤((R*(LP+1):ℕ):ℝ)*factor:=by
    have poly:(1+(LP+T:ℕ):ℝ)≤((LP+1:ℕ):ℝ)*(1+(T:ℝ)):=by exact_mod_cast (show 1+(LP+T)≤(LP+1)*(1+T) by nlinarith)
    have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left poly (Nat.cast_nonneg R)) (by linarith : 0≤F)
    have time_:(t:ℝ)≤(R:ℝ)*(1+((LP+T:ℕ):ℝ))*F:=ht
    apply time_.trans;simpa only [factor,Nat.cast_mul,mul_assoc] using h'
  have elapsed : (u:ℝ)≤((H0+1:ℕ):ℝ)+(t:ℝ):=by exact_mod_cast hu
  have time_:(u:ℝ)≤(P:ℝ)*factor:=calc
    (u:ℝ)≤((H0+1:ℕ):ℝ)+(t:ℝ):=elapsed
    _≤((H0+1:ℕ):ℝ)*factor+((R*(LP+1):ℕ):ℝ)*factor:=add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) factor1) outCost
    _=((H0+1+R*(LP+1):ℕ):ℝ)*factor:=by push_cast;ring
    _≤(P:ℝ)*factor:=mul_le_mul_of_nonneg_right (by exact_mod_cast (show H0+1+R*(LP+1)≤P by omega)) (by linarith)
  have R0:R≤R*(LP+1):=Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  have space:max H0 (R+c*(LP+W))≤P+c*W:=by rw [Nat.mul_add];omega
  exact ⟨u,by simpa only [factor,mul_assoc] using time_,space_mono done space⟩

theorem original (L:Decider) (l:Fin L.k) (density:ℝ) (hd:0≤density):
    ∃D:Decider,∃o:Fin D.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧ ∀(p:Problem) (k T W:ℕ),
      2≤p.x.w→ (p.x.I:ℝ)≤density*p.x.w → (∀j,(p.x.scope j).length≤k) → Evaluates p L l T W→
      let P:=A*(p.size+1)^e
      ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*(2:ℝ)^(C*rate p.x.w (max 1 (k:ℝ))) ∧
        FileCall.Returns D o (Fields.word p.source) (Fields.word p.output) t (P+c*W) := by
  obtain ⟨D,o,B,b,c,K,K0,go⟩:=measured_machine L l
  refine ⟨D,o,B*4^b,b,c,K*(8*density+3),mul_nonneg K0 (by linarith),?_⟩
  intro p k T W _ sparse width eval_
  obtain ⟨t,ht,out⟩:=go p T W eval_
  have src:=description p
  have grow:B*(p.given.main+1)^b≤(B*4^b)*(p.size+1)^b:=by
    rw [Nat.mul_assoc,←Nat.mul_pow];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have price:=sparse_price p.x density hd k sparse width
  have exp_:(2:ℝ)^(K*p.x.partition.charge)≤(2:ℝ)^((K*(8*density+3))*rate p.x.w (max 1 (k:ℝ))):=by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left price K0)
  refine ⟨t,ht.trans ?_,space_mono out (Nat.add_le_add_right grow _)⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr grow) (by positivity)) exp_ (by positivity) (by positivity)

end Paper7.CircuitBlocks.SparseCSP
#print axioms Paper7.CircuitBlocks.SparseCSP.original
