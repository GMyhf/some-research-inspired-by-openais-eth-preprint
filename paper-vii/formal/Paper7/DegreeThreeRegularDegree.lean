import Paper7.DegreeThreeDegree

/-! Directed valence counts on the literal named-edge graph. Both
half-edge fibres are ordinary subtypes of its actual edge set. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Regular
open scoped Classical
variable {V E:Type}
abbrev Out (G:Graph V E) (v:V):={e:E//G.src e=v}
abbrev In_ (G:Graph V E) (v:V):={e:E//G.dst e=v}
def Through (G:Graph V E) (v:V):Prop:=(∃e,G.src e=v) ∧ ∃e,G.dst e=v
def sides (G:Graph V E) (loop:G.Loopless) (v:V):G.Incident v≃(Out G v⊕In_ G v) where
  toFun e:=if h:G.src e.val=v then .inl ⟨e.val,h⟩ else .inr ⟨e.val,e.property.resolve_left h⟩
  invFun:=Sum.elim (fun e=>⟨e.val,Or.inl e.property⟩) (fun e=>⟨e.val,Or.inr e.property⟩)
  left_inv e:=by
    apply Subtype.ext
    by_cases h:G.src e.val=v <;>simp [h]
  right_inv:=by
    rintro (e|e)
    · simp only [Sum.elim_inl,dif_pos e.property]
    · have h:G.src e.val≠v:=fun h=>loop e.val (h.trans e.property.symm)
      simp only [Sum.elim_inr,dif_neg h]
theorem directed [Finite E] (G:Graph V E) (loop:G.Loopless) (v:V) (both:Through G v) (lim:G.Degree v≤3):
    Nat.card (Out G v)≤2 ∧ Nat.card (In_ G v)≤2:=by
  obtain ⟨⟨e,he⟩,⟨f,hf⟩⟩:=both
  have left_:0<Nat.card (Out G v):=Nat.card_pos_iff.mpr ⟨⟨⟨e,he⟩⟩,inferInstance⟩
  have right_:0<Nat.card (In_ G v):=Nat.card_pos_iff.mpr ⟨⟨⟨f,hf⟩⟩,inferInstance⟩
  have e_:G.Degree v=Nat.card (Out G v)+Nat.card (In_ G v):=by rw [Graph.Degree,Nat.card_congr (sides G loop v),Nat.card_sum]
  omega
theorem counted (G:Graph V E) (v:V) (k:ℕ) (a:Fin k→E) (inj:Function.Injective a)
    (inside:∀i,G.src (a i)=v ∨ G.dst (a i)=v)
    (cover:∀e,G.src e=v ∨ G.dst e=v→∃i,a i=e):G.Degree v=k:=by
  let f:Fin k→G.Incident v:=fun i=>⟨a i,inside i⟩
  let eq:Fin k≃G.Incident v:=Equiv.ofBijective f ⟨fun _ _ h=>inj (congrArg Subtype.val h),by
    intro e;obtain ⟨i,p⟩:=cover e.val e.property;exact ⟨i,Subtype.ext p⟩⟩
  simpa only [Nat.card_fin] using (Nat.card_congr eq).symm
end Paper7.DegreeThreeHamiltonian.Regular
#print axioms Paper7.DegreeThreeHamiltonian.Regular.directed
#print axioms Paper7.DegreeThreeHamiltonian.Regular.counted
