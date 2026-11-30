import Paper7.NormalBarrierRecordCorrelation
import Paper7.NormalBarrierQuadraticBox
import Paper7.DNNFCentral

/-! The same product law on all original bits is conditioned once on
the graph's actual positive inputs. The unconditional positive mass
has the Harris product lower bound over all real unoriented edges. -/

noncomputable section
namespace Paper7.NormalBarrier.Records
open scoped BigOperators
open Crossing DNNF
variable {V:Type} [LinearOrder V] [Fintype V]

def clause (e:V×V) (x:V→Bool) := x e.1=true ∨ x e.2=true

def satisfies (E:Finset (V×V)) (x:V→Bool) := ∀e∈E,clause e x

omit [Fintype V] [LinearOrder V] in
theorem clause_increasing (e:V×V) : Increasing (clause e) := by
  intro x y le h
  rcases h with h|h
  · left; have := le e.1; rw [h] at this; exact le_antisymm le_top this
  · right; have := le e.2; rw [h] at this; exact le_antisymm le_top this

omit [Fintype V] [LinearOrder V] in
theorem satisfies_increasing (E:Finset (V×V)) : Increasing (satisfies E) :=
  fun x y le h e m => clause_increasing e x y le (h e m)

theorem actual (G:Graph V) (x:V→Bool) : satisfies (graphEdges G) x ↔ G.pos x := by
  constructor
  · intro all a b adj
    have ne : a≠b := by rintro rfl; exact G.loopless a adj
    rcases lt_or_gt_of_ne ne with h|h
    · exact all (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,adj⟩)
    · exact (all (b,a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,G.symm adj⟩)).symm
  · exact fun h e mem => h _ _ (Finset.mem_filter.mp mem).2.2

theorem mass_complement (p:ℝ) (P:(V→Bool)→Prop) :
    mass (mu p) P+mass (mu p) (fun x => ¬P x)=1 := by
  have each (x:V→Bool) : mu p x*ind (P x)+mu p x*ind (¬P x)=mu p x := by by_cases h:P x <;> simp [ind,h]
  simp only [mass,←Finset.sum_add_distrib,each,prob_all]

theorem clause_prob (p:ℝ) (e:V×V) (ne:e.1≠e.2) :
    mass (mu p) (clause e)=1-p^2 := by
  have negEq : (fun x:V→Bool => ¬clause e x)=(fun x => ∀i∈({e.1,e.2}:Finset V),x i=false) := by
    funext x; apply propext; cases a:x e.1 <;> cases b:x e.2 <;> simp [clause,a,b]
  have h := mass_complement p (clause e)
  rw [negEq,fixed,Finset.card_pair ne] at h
  simp [coin] at h; linarith

theorem family_prob (E:Finset (V×V)) (ne:∀e∈E,e.1≠e.2) {p:ℝ} (hp:0≤p) (hp':p≤1) :
    (1-p^2)^E.card≤mass (mu p) (satisfies E) := by
  induction E using Finset.induction_on with
  | empty => simp [mass,satisfies,ind,prob_all]
  | @insert e E fresh ih =>
    have one := clause_prob p e (ne e (Finset.mem_insert_self ..))
    have lower := ih (fun f m => ne f (Finset.mem_insert_of_mem m))
    have pos := mass_nonneg (mu_nonneg hp hp') (clause e)
    have h := harris hp hp' (satisfies E) (clause e) (satisfies_increasing _) (clause_increasing _)
    have eq : (fun x => satisfies E x ∧ clause e x)=satisfies (insert e E) := by
      funext x; apply propext; simp only [satisfies,Finset.forall_mem_insert]; exact and_comm
    rw [eq] at h
    rw [Finset.card_insert_of_notMem fresh,pow_succ]
    exact (mul_le_mul_of_nonneg_right lower (one ▸ pos)).trans (by simpa only [one] using h)

theorem positive_mass (G:Graph V) {p:ℝ} (hp:0≤p) (hp':p≤1) :
    (1-p^2)^(graphEdges G).card≤mass (mu p) G.pos := by
  have eq : satisfies (graphEdges G)=G.pos := funext (fun x => propext (actual G x))
  rw [←eq]
  exact family_prob _ (fun e m => (Finset.mem_filter.mp m).2.1.ne) hp hp'

theorem edge_halves (G:Graph V) (Δ:ℕ) (degree:∀v,(G.adj v).card≤Δ) :
    2*(graphEdges G).card≤Fintype.card V*Δ := by
  let orient : Bool×↥(graphEdges G)→↥G.edges := fun ⟨b,e⟩ =>
    if b then ⟨e.val,(G.mem_edges ..).mpr (Finset.mem_filter.mp e.property).2.2⟩
    else ⟨e.val.swap,(G.mem_edges ..).mpr (G.symm (Finset.mem_filter.mp e.property).2.2)⟩
  have inj : Function.Injective orient := by
    rintro ⟨b,e⟩ ⟨c,f⟩ eq
    have h := congrArg Subtype.val eq
    have a := (Finset.mem_filter.mp e.property).2.1
    have z := (Finset.mem_filter.mp f.property).2.1
    cases b <;> cases c <;> simp [orient] at h
    · exact Prod.ext rfl (Subtype.ext h)
    · have l := congrArg Prod.fst h; have r := congrArg Prod.snd h
      change e.val.2=f.val.1 at l; change e.val.1=f.val.2 at r
      exact (a.asymm (l ▸ r ▸ z)).elim
    · have l := congrArg Prod.fst h; have r := congrArg Prod.snd h
      change e.val.1=f.val.2 at l; change e.val.2=f.val.1 at r
      exact (a.asymm (l ▸ r ▸ z)).elim
    · exact Prod.ext rfl (Subtype.ext h)
  have lower := Fintype.card_le_of_injective orient inj
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at lower
  exact lower.trans (G.edges_card Δ degree)

end Paper7.NormalBarrier.Records

#print axioms Paper7.NormalBarrier.Records.positive_mass
#print axioms Paper7.NormalBarrier.Records.edge_halves
