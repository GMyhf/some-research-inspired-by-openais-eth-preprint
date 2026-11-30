import Paper7.RegionDeploymentStorage
/-! A regional specification concerns the ground program on its actual bit
argument. It is independent of previously stored rows and contains no
contraction algorithm, global schedule, or table running-time assertion. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Source
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

def plain (x:Source) (v j:ℕ):Row:=
  ⟨x.limit,x.original,v,x.region v,x.rows.drop (v+1),MaskFile.mask (x.region v).ports j,[]⟩

def Ground (x:Source) (f:x.Values) (D:Decider) (d:Fin D.k) (M J W:ℕ) (T:ℕ→ℕ):Prop:=
  ∀v<x.rows.length,∀j<x.entries v,
    (f v j).value.natAbs≤2^(x.region v).budget ∧
    Local (x.plain v j) (f v j) D d (x.expected f) (x.legal v) M J (T v) W

def rowPrice (x:Source) (C:ℝ) (T:ℕ→ℕ) (v:ℕ):ℝ:=(1+(T v:ℝ))*(2:ℝ)^(C*(x.region v).cost)
def measure (x:Source) (M J:ℕ):=x.tapeLength+NativeIntegerCRT.width x.limit+M+J+3

theorem price_one (x:Source) {C:ℝ} (hc:0≤C) (T:ℕ→ℕ) (v:ℕ):1≤x.rowPrice C T v:=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (Real.one_le_rpow (by norm_num) (mul_nonneg hc (CircuitBlocks.fee_nonneg ..)))

theorem paid_step (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
    ∀(x:Source) (f:x.Values) (M J W:ℕ) (T:ℕ→ℕ),x.Ground f D d M J W T→∀j<x.total,
    let P:=A*(x.measure M J+1)^e
    ∃t:ℕ,(t:ℝ)≤(P:ℝ)*x.rowPrice C T (x.vertex j) ∧ FileCall.Returns Z o (Fields.word (false::x.state f j))
      (Fields.word (decide (j+1=x.total)::x.state f (j+1))) t (P+c*W):=by
  obtain ⟨L,l,H,h,c,C,hC,runs⟩:=regional_row D d
  obtain ⟨Z,o,B,b,advance⟩:=Cursor.step L l
  have poly:PolyBound (fun n=>H*(n+1)^h+B*(n+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨Z,o,A,e,c,C,hC,?_⟩;intro x f M J W T local_ j hj
  let v:=x.vertex j;let k:=x.cursor j;let z:=x.visit f j hj;let N:=x.measure M J;let P:=A*(N+1)^e
  have present:v<x.rows.length:=x.current_live hj
  obtain ⟨height,ground⟩:=local_ v present k (x.position j).2
  obtain ⟨t,ht,ret⟩:=runs z.row (f v k) (x.expected f) (x.legal v) M J (T v) W height ground (x.at_predecessor f hj)
  let own:=H*(z.row.state.length+M+J+1)^h;let plus:=B*(z.input.length+z.reply.length+1)^b
  obtain ⟨q,hq,done_⟩:=advance z t (own+c*W) ret
  have slot_:z.row.state.length≤x.tapeLength:=x.row_length f hj
  have ans:z.reply.length≤NativeIntegerCRT.width x.limit+1:=x.file_width f present k
  have input_:z.input.length=z.row.state.length+1:=rfl
  have H0:own≤H*(N+1)^h:=by
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;change _≤x.tapeLength+NativeIntegerCRT.width x.limit+M+J+3+1;omega
  have B0:plus≤B*(N+1)^b:=by
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;change _≤x.tapeLength+NativeIntegerCRT.width x.limit+M+J+3+1;omega
  have full:H*(N+1)^h+B*(N+1)^b≤P:=pay N
  have price:plus+own≤P:=by omega
  have mark:x.state f j=z.row.state:=if_pos hj
  have before:z.input=false::x.state f j:=congrArg (false::·) mark.symm
  have after:=x.carried f hj
  have mem:=space_mono done_ (show plus+(own+c*W)≤P+c*W by omega)
  rw [before,after] at mem
  have total:(t:ℝ)≤(own:ℝ)*x.rowPrice C T v:=by simpa only [rowPrice,mul_assoc] using ht
  have spent:(q:ℝ)≤(plus:ℝ)+(t:ℝ):=by exact_mod_cast hq
  have ownPrice:((plus:ℝ)+(own:ℝ))*x.rowPrice C T v≤(P:ℝ)*x.rowPrice C T v:=by
    apply mul_le_mul_of_nonneg_right _ ((zero_le_one' ℝ).trans (x.price_one hC T v));exact_mod_cast price
  refine ⟨q,?_,mem⟩
  apply spent.trans;apply le_trans _ ownPrice;rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (x.price_one hC T v)) total

theorem sum_rows (x:Source) (R:ℕ→ℝ) (m:ℕ):
    (∑j∈Finset.range (x.offset m),R (x.vertex j))=∑v∈Finset.range m,((x.entries v:ℝ)*R v):=by
  induction m with
  | zero=>simp [offset]
  | succ m ih=>
    change (∑j∈Finset.range (x.offset m+x.entries m),R (x.vertex j))=_
    rw [Finset.sum_range_add,ih,Finset.sum_range_succ];congr 1
    calc (∑j∈Finset.range (x.entries m),R (x.vertex (x.offset m+j)))=∑_j∈Finset.range (x.entries m),R m:=by
          apply Finset.sum_congr rfl;intro j hj;have cap:=Finset.mem_range.mp hj
          exact congrArg R (x.locate (Nat.le_add_right ..) (by change x.offset m+j<x.offset m+x.entries m;omega))
         _=(x.entries m:ℝ)*R m:=by simp

end Paper7.RegionHierarchy.Deployment.Source
#print axioms Paper7.RegionHierarchy.Deployment.Source.paid_step
