import Paper7.DegreeThreeSplitPaths

/-! The actual split preserves simplicity, looplessness and the total
incident degree bound, including both distinct designated endpoints. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Split
open scoped Classical
variable {V E:Type}

theorem loopless (G:Graph V E) (s:V) (h:G.Loopless):(graph G s).Loopless:=by
  intro e same
  have eq:=congrArg (collapse s) same
  change G.src e=collapse s ((graph G s).dst e) at eq
  rw [collapse_target] at eq
  exact h e eq

theorem simple (G:Graph V E) (s:V)
    (h:Function.Injective (fun e=>(G.src e,G.dst e))):
    Function.Injective (fun e=>((graph G s).src e,(graph G s).dst e)):=by
  intro e f eq
  apply h
  refine Prod.ext (Sum.inl.inj (congrArg Prod.fst eq)) ?_
  exact (collapse_target G s e).symm.trans
    ((congrArg (collapse s) (congrArg Prod.snd eq)).trans (collapse_target G s f))

theorem old_incident (G:Graph V E) (s v:V) (e:E)
    (h:(graph G s).src e=.inl v ∨ (graph G s).dst e=.inl v):
    G.src e=v ∨ G.dst e=v:=by
  rcases h with h|h
  · exact .inl (Sum.inl.inj h)
  · change (if G.dst e=s then Sum.inr (0:Fin 1) else Sum.inl (G.dst e))=Sum.inl v at h
    by_cases same:G.dst e=s
    · rw [if_pos same] at h
      cases h
    · rw [if_neg same] at h
      exact .inr (Sum.inl.inj h)

theorem new_incident (G:Graph V E) (s:V) (e:E)
    (h:(graph G s).src e=.inr 0 ∨ (graph G s).dst e=.inr 0):G.dst e=s:=by
  rcases h with h|h
  · cases h
  · change (if G.dst e=s then Sum.inr (0:Fin 1) else Sum.inl (G.dst e))=Sum.inr 0 at h
    by_cases same:G.dst e=s
    · exact same
    · rw [if_neg same] at h
      cases h

def oldEmbedding (G:Graph V E) (s v:V):(graph G s).Incident (.inl v)↪G.Incident v where
  toFun e:=⟨e.val,old_incident G s v e.val e.property⟩
  inj':=fun _ _ eq=>Subtype.ext (congrArg (fun z:G.Incident v=>z.val) eq)

def newEmbedding (G:Graph V E) (s:V):(graph G s).Incident (.inr 0)↪G.Incident s where
  toFun e:=⟨e.val,.inr (new_incident G s e.val e.property)⟩
  inj':=fun _ _ eq=>Subtype.ext (congrArg (fun z:G.Incident s=>z.val) eq)

theorem subcubic [Finite E] (G:Graph V E) (s:V) (h:G.Subcubic):(graph G s).Subcubic:=by
  rintro (v|i)
  · exact (Finite.card_le_of_embedding (oldEmbedding G s v)).trans (h v)
  · have eq:i=0:=Subsingleton.elim _ _
    subst i
    exact (Finite.card_le_of_embedding (newEmbedding G s)).trans (h s)

end Paper7.DegreeThreeHamiltonian.Split
#print axioms Paper7.DegreeThreeHamiltonian.Split.subcubic
