import Paper7.WilliamsIKWMean

/-! A bad protocol accepting every generator seed has a fixed round and
fixed outside coordinates with many bad target-row evaluations. Uniformity
of overwriting follows from an explicit involution exchanging coordinate
sections with the extra independent vector. -/
noncomputable section
namespace Paper7.WilliamsIKW.Sampling
open Finset
open scoped BigOperators
theorem card_mark (A:Type) [Fintype A] (p:A→Prop):
    mean (fun a=>mark (p a))=(by classical exact ((univ.filter p).card:ℝ))/(Fintype.card A:ℝ):=by
  classical
  unfold mean mark
  congr 1
  simp
theorem exists_ge {A:Type} [Fintype A] [Nonempty A] (f:A→ℝ):∃a,mean f≤f a:=by
  classical
  obtain ⟨a,_,top⟩:=Finset.exists_max_image (Finset.univ:Finset A) f Finset.univ_nonempty
  exact ⟨a,(le f _ (fun b=>top b (mem_univ b))).trans_eq (const (f a))⟩
theorem round_density {I A:Type} [Fintype I] [Fintype A] [Nonempty A] (p:I→A→Prop)
    (hit:∀a,∃i,p i a):∃i,1≤(Fintype.card I:ℝ)*mean (fun a=>mark (p i a)):=by
  classical
  obtain ⟨i,_⟩:=hit (Classical.arbitrary A);letI:Nonempty I:=⟨i⟩
  let f:=fun i:I=>mean (fun a=>mark (p i a))
  obtain ⟨j,high⟩:=exists_ge f
  have good (a:A):(1:ℝ)≤∑k:I,mark (p k a):=by
    obtain ⟨k,ok⟩:=hit a
    exact (mark_true ok).symm.le.trans (Finset.single_le_sum (fun n _=>nonneg (p n a)) (mem_univ k))
  have one:1≤∑i:I,f i:=by
    rw [←sum (fun k a=>mark (p k a))]
    exact (const 1).symm.le.trans (le _ _ good)
  refine ⟨j,one.trans ?_⟩
  have pos:(0:ℝ)<Fintype.card I:=by exact_mod_cast Fintype.card_pos
  simpa only [mean,mul_comm (f j)] using (div_le_iff₀ pos).mp high

theorem prod_mean {A B:Type} [Fintype A] [Fintype B] (f:A×B→ℝ):
    mean f=mean (fun a=>mean (fun b=>f (a,b))):=by
  unfold mean;rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←Finset.sum_div,div_div,mul_comm]

abbrev Seed (J S F:Type):=J→S→F
def project {J S F:Type} (a:J→S) (z:Seed J S F):J→F:=fun j=>z j (a j)
def overwrite {J S F:Type} [DecidableEq S] (a:J→S) (z:Seed J S F) (u:J→F):Seed J S F:=
  fun j t=>if t=a j then u j else z j t
theorem project_overwrite {J S F:Type} [DecidableEq S] (a:J→S) (z:Seed J S F) (u:J→F):
    project a (overwrite a z u)=u:=by funext j;simp [project,overwrite]
def swapRow {J S F:Type} [DecidableEq S] (a:J→S):(Seed J S F×(J→F))≃(Seed J S F×(J→F)):=by
  let sw:=fun z:Seed J S F×(J→F)=>(overwrite a z.1 z.2,project a z.1)
  have inv:Function.Involutive sw:=by
    intro z;apply Prod.ext
    · funext j t;by_cases h:t=a j <;>simp [sw,overwrite,project,h]
    · exact project_overwrite .. 
  exact ⟨sw,sw,inv,inv⟩
theorem sliced {I J S F:Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]
    [Fintype F] [Nonempty F] (row:I→J→S) (p:I→Seed J S F→Prop)
    (hit:∀z,∃i,p i z):∃i,∃outside:Seed J S F,
    1≤(Fintype.card I:ℝ)*mean (fun u=>mark (p i (overwrite (row i) outside u))):=by
  classical
  obtain ⟨i,den⟩:=round_density p hit
  let q:=fun z:Seed J S F×(J→F)=>mark (p i z.1)
  have init:mean q=mean (fun z=>mark (p i z)):=by
    simpa only [q,mul_one,const] using independent (fun z=>mark (p i z)) (fun _:(J→F)=>(1:ℝ))
  have eq_:mean (fun z=>mean (fun u=>mark (p i (overwrite (row i) z u))))=mean (fun z=>mark (p i z)):=by
    exact (prod_mean (fun zu:Seed J S F×(J→F)=>q (swapRow (row i) zu))).symm.trans ((equiv _ q).trans init)
  obtain ⟨z,top⟩:=exists_ge (fun z=>mean (fun u=>mark (p i (overwrite (row i) z u))))
  rw [eq_] at top;exact ⟨i,z,den.trans (mul_le_mul_of_nonneg_left top (Nat.cast_nonneg _))⟩
end Paper7.WilliamsIKW.Sampling
#print axioms Paper7.WilliamsIKW.Sampling.sliced
