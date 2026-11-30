import Paper7.NormalBarrierAcceptLaw

/-! Every cross-cut rectangle factors under the one global independent
input distribution. Every safe rectangle fixes an actual distinct
original coordinate for each edge of an induced crossing matching. -/

noncomputable section
namespace Paper7.NormalBarrier.Records
open scoped BigOperators
open DNNF Crossing
variable {V:Type} [Fintype V] [DecidableEq V] {G:Graph V} {S:Finset V}

def parts (S:Finset V) : (V→Bool)≃(S→Bool)×(↥(Sᶜ:Finset V)→Bool) where
  toFun z := (fun i => z i.val,fun i => z i.val)
  invFun xy v := if h:v∈S then xy.1 ⟨v,h⟩ else xy.2 ⟨v,Finset.mem_compl.mpr h⟩
  left_inv z := by funext i; by_cases h:i∈S <;> simp [h]
  right_inv xy := by
    rcases xy with ⟨x,y⟩; apply Prod.ext
    · funext i; simp [i.property]
    · funext i; simp [Finset.mem_compl.mp i.property]

theorem cut_mu (S:Finset V) (p:ℝ) (z:V→Bool) : mu p z=mu p ((parts S z).1)*mu p ((parts S z).2) := by
  change (∏i,coin p (z i))=(∏i:S,coin p (z i.val))*∏i:↥(Sᶜ:Finset V),coin p (z i.val)
  rw [Finset.prod_coe_sort S (fun i => coin p (z i)),Finset.prod_coe_sort Sᶜ (fun i => coin p (z i)),Finset.prod_mul_prod_compl]

def rectangle (S:Finset V) (L:(S→Bool)→Prop) (R:(↥(Sᶜ:Finset V)→Bool)→Prop) (z:V→Bool) :=
  L ((parts S z).1)∧R ((parts S z).2)

theorem rectangle_mass (S:Finset V) (p:ℝ) (L:(S→Bool)→Prop) (R:(↥(Sᶜ:Finset V)→Bool)→Prop) :
    mass (mu p) (rectangle S L R)=mass (mu p) L*mass (mu p) R := by
  let f (xy:(S→Bool)×(↥(Sᶜ:Finset V)→Bool)) := mu p xy.1*mu p xy.2*ind (L xy.1∧R xy.2)
  have eq : mass (mu p) (rectangle S L R)=∑z,f (parts S z) := by
    unfold mass
    apply Finset.sum_congr rfl; intro z _; rw [cut_mu S p z]; rfl
  rw [eq,Equiv.sum_comp]; exact pair_mass (mu p) (mu p) L R

theorem is_rectangle (S:Finset V) (L:(S→Bool)→Prop) (R:(↥(Sᶜ:Finset V)→Bool)→Prop) :
    Rectangle S (rectangle S L R) := by
  intro x y hx hy
  have l : (parts S (mix S x y)).1=(parts S x).1 := by funext i; exact if_pos i.property
  have r : (parts S (mix S x y)).2=(parts S y).2 := by funext i; exact if_neg (Finset.mem_compl.mp i.property)
  unfold rectangle; rw [l,r]; exact ⟨hx.1,hy.2⟩

theorem matching_forces (M:Matching G S) (Q:(V→Bool)→Prop) (box:Rectangle S Q) (safe:∀z,Q z→G.pos z) :
    M.edges.card≤(forced Q).card := by
  classical
  have endpoints (e:M.edges) := G.cross_forces box safe (M.crosses e.property)
  let pick (e:M.edges) : V := if left e.val∈forced Q then left e.val else right e.val
  have active (e:M.edges) : pick e∈forced Q := by
    by_cases h:left e.val∈forced Q
    · simp [pick,h]
    · simpa only [pick,if_neg h] using (endpoints e).resolve_left h
  have atEnd (e:M.edges) : pick e∈ends e.val := by
    unfold pick; split <;> simp [ends,left,right]
  let into (e:M.edges) : ↥(forced Q) := ⟨pick e,active e⟩
  have inj : Function.Injective into := by
    intro i j eq
    have same : pick i=pick j := congrArg Subtype.val eq
    apply M.same_if_close (atEnd i) (atEnd j)
    rw [same]; exact Finset.mem_insert_self .. 
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective into inj

theorem safe_cut (M:Matching G S) (p:ℝ) (hp:0≤p) (hp':p≤1)
    (L:(S→Bool)→Prop) (R:(↥(Sᶜ:Finset V)→Bool)→Prop) (safe:∀z,rectangle S L R z→G.pos z) :
    mass (mu p) L*mass (mu p) R≤(1-p)^M.edges.card := by
  let Q := rectangle S L R
  have h := matching_forces M Q (is_rectangle S L R) safe
  have fixedOne := (mass_mono (mu_nonneg hp hp') (fun z (q:Q z) i (hi:i∈forced Q) => mem_forced.mp hi z q)).trans_eq
    (fixed p (forced Q) true)
  rw [←rectangle_mass S]
  exact fixedOne.trans (pow_le_pow_of_le_one (sub_nonneg.mpr hp') (by linarith) h)

end Paper7.NormalBarrier.Records

#print axioms Paper7.NormalBarrier.Records.safe_cut
