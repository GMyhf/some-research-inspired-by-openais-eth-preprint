import Paper7.DegreeThreePlaneCover
import Paper7.DegreeThreePlaneDeckTails

/-! During a bank of crossbar splits the only new parallel choices are
the two advertised flags of each split. Every other ambiguity retains
an original witness, including the selected tails used in future work. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.PlaneCover
open Series
open scoped Classical
variable {L V E:Type}
def colored (p:L→Prop):(k:ℕ)→Labels L k→Prop
  | 0=>p
  | k+1=>Sum.elim (colored p k) (fun _=>True)
def visible (W:Wired L) (test:L→Prop) (rest:W.E→Prop) (e:W.E):Prop:=
  (∃l,test l ∧ e=W.signal l) ∨ rest e

theorem spare (G:Graph V E) (a:E) (i:Fin 4) (e:Diamond.Edges a)
    (s:(Diamond.graph G a).src e=(Diamond.graph G a).src (.inr i))
    (t:(Diamond.graph G a).dst e=(Diamond.graph G a).dst (.inr i)):
    e=.inr i ∨ i=1 ∨ i=2:=by
  rcases e with e|j
  · fin_cases i <;>simp [Diamond.graph,Diamond.src,Diamond.dst] at s t
  · fin_cases i <;>fin_cases j <;>simp [Diamond.graph,Diamond.src,Diamond.dst] at s t ⊢

theorem split_cover (W:Wired L) (a:L) (side:Bool) (p:L→Prop) (b:W.E→Prop) (old:Covers W.G (visible W p b)):
    Covers (DiamondWiring.split W a).G (visible (DiamondWiring.split W a) (Sum.elim p (fun _=>True))
      (image (Tails.split (W.signal a) (fun _=>side)) b)):=by
  let c:=visible (DiamondWiring.split W a) (Sum.elim p (fun _=>True)) (image (Tails.split (W.signal a) (fun _=>side)) b)
  have retained (e:Diamond.Kept (W.signal a)) (h:visible W p b e.val):c (.inl e):=by
    rcases h with ⟨l,hl,eq⟩|hb
    · left;refine ⟨.inl l,hl,?_⟩
      change .inl e=Diamond.encode (W.signal a) (W.signal l)
      rw [←eq,Diamond.encode,dif_neg e.property]
    · right;exact ⟨e.val,hb,by simp only [Tails.split,dif_neg e.property]⟩
  have flag (i:Fin 4) (h:i=1∨i=2):c (.inr i):=by
    rcases h with rfl|rfl
    · exact .inl ⟨.inr true,True.intro,rfl⟩
    · exact .inl ⟨.inr false,True.intro,rfl⟩
  rintro (e|i) f hs hd
  · rcases f with f|j
    · rcases old e.val f.val (Sum.inl.inj hs) (Sum.inl.inj hd) with eq|he|hf
      · exact .inl (congrArg Sum.inl (Subtype.ext eq))
      · exact .inr (.inl (retained e he))
      · exact .inr (.inr (retained f hf))
    · rcases spare W.G (W.signal a) j (.inl e) hs hd with eq|h
      · exact .inl eq
      · exact .inr (.inr (flag j h))
  · rcases spare W.G (W.signal a) i f hs.symm hd.symm with eq|h
    · exact .inl eq.symm
    · exact .inr (.inl (flag i h))

theorem deck (W:Wired L) (tr:ℕ→L) (side:ℕ→Bool) (p:L→Prop) (b:W.E→Prop)
    (old:Covers W.G (visible W p b)):(k:ℕ)→(hard:∀i<k,∀t:W.G.Tour,t.Uses (W.signal (tr i)))→
      Covers (Series.deck W tr k).G
        (visible (Series.deck W tr k) (colored p k) (image (DeckTails.build W tr side k hard).extent b))
  | 0,_=>mono old (by rintro e (mark|h);exact .inl mark;exact .inr ⟨e,h,rfl⟩)
  | k+1,hard=>by
    let h:=fun i (hi:i<k)=>hard i (by omega)
    let R:=DeckTails.build W tr side k h
    apply mono (split_cover (Series.deck W tr k) (keep k (tr k)) (side k) (colored p k)
      (image R.extent b) (deck W tr side p b old k h))
    intro e he;rcases he with mark|⟨_,⟨u,hb,rfl⟩,eq⟩
    · exact .inl mark
    · exact .inr ⟨u,hb,eq⟩
end Paper7.DegreeThreeHamiltonian.PlaneCross.PlaneCover
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.PlaneCover.deck
