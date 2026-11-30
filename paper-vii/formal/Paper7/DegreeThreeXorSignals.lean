import Paper7.DegreeThreeXorBijection

/-! Every old edge retains a distinct signal edge after replacement.
The two replaced signals are the two opposite central gadget edges. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.XorGraph
open Equiv Equiv.Perm
open scoped Classical
variable {V E:Type}

def transport (a b:E) (e:E):Edges a b:=
  if ha:e=a then .inr 7 else if hb:e=b then .inr 10 else .inl ⟨e,ha,hb⟩

def signalDecode (a b:E):Edges a b→E
  | .inl e=>e.val
  | .inr i=>if i=10 then b else a

theorem signal_decode (a b e:E):signalDecode a b (transport a b e)=e:=by
  unfold transport
  split_ifs with ha hb
  · subst e;rfl
  · subst e;rfl
  · rfl

def signalEmbedding (a b:E):E↪Edges a b:=⟨transport a b,by
  intro e f eq
  simpa only [signal_decode] using congrArg (signalDecode a b) eq⟩

variable [DecidableEq V] [Fintype V]

theorem other_mark (G:Graph V E) (a b:E) (x:Choices G a b):
    (build G a b x).Uses (.inr 10) ↔ x.2.val.Uses b:=by
  have by_mode:(build G a b x).Uses (.inr 10) ↔ x.1=false:=by
    change Sum.inr (internal x.1 5)=Sum.inr (10:Fin 14) ↔ x.1=false
    cases x.1 <;>simp [internal]
  rw [by_mode]
  rcases x with ⟨mode,⟨t,good⟩⟩
  cases mode with
  | false=>exact iff_of_true rfl good.1
  | true=>exact iff_of_false (by decide:true≠false) good.2

theorem transported (G:Graph V E) (a b:E) (x:Choices G a b) (e:E):
    (build G a b x).Uses (transport a b e) ↔ x.2.val.Uses e:=by
  unfold transport
  split_ifs with ha hb
  · subst e;exact mark_original G a b x
  · subst e;exact other_mark G a b x
  · exact retained_used G a b x ⟨e,ha,hb⟩

def Exclusive (G:Graph V E) (a b:E) (t:G.Tour):Prop:=
  (t.Uses a ∧ ¬t.Uses b) ∨ (t.Uses b ∧ ¬t.Uses a)

def forgetChoice (G:Graph V E) (a b:E) (x:Choices G a b):{t:G.Tour // Exclusive G a b t}:=
  ⟨x.2.val,by
    rcases x with ⟨mode,⟨t,good⟩⟩
    cases mode with
    | true=>exact .inl good
    | false=>exact .inr good⟩

omit [DecidableEq V] [Fintype V] in
theorem choice_injective (G:Graph V E) (a b:E):Function.Injective (forgetChoice G a b):=by
  rintro ⟨m,⟨p,hp⟩⟩ ⟨n,⟨q,hq⟩⟩ eq
  have same:p=q:=congrArg Subtype.val eq
  cases same
  cases m <;>cases n
  · rfl
  · exact False.elim (hp.2 hq.1)
  · exact False.elim (hp.2 hq.1)
  · rfl

omit [DecidableEq V] [Fintype V] in
theorem choice_surjective (G:Graph V E) (a b:E):Function.Surjective (forgetChoice G a b):=by
  rintro ⟨t,ht⟩
  rcases ht with front|back
  · exact ⟨⟨true,⟨t,front⟩⟩,rfl⟩
  · exact ⟨⟨false,⟨t,back⟩⟩,rfl⟩

def choiceEquiv (G:Graph V E) (a b:E):Choices G a b≃{t:G.Tour // Exclusive G a b t}:=
  Equiv.ofBijective (forgetChoice G a b) ⟨choice_injective G a b,choice_surjective G a b⟩

def originalEquiv (G:Graph V E) (a b:E) (different:a≠b):
    {t:G.Tour // Exclusive G a b t}≃(graph G a b).Tour:=
  (choiceEquiv G a b).symm.trans (equivalence G a b different)

theorem original_signal (G:Graph V E) (a b:E) (different:a≠b)
    (t:{t:G.Tour // Exclusive G a b t}) (e:E):
    (originalEquiv G a b different t).Uses (transport a b e) ↔ t.val.Uses e:=by
  have h:=transported G a b ((choiceEquiv G a b).symm t) e
  have same:((choiceEquiv G a b).symm t).2.val=t.val:=
    congrArg Subtype.val ((choiceEquiv G a b).apply_symm_apply t)
  exact h.trans (same ▸ Iff.rfl)

end Paper7.DegreeThreeHamiltonian.XorGraph
#print axioms Paper7.DegreeThreeHamiltonian.XorGraph.originalEquiv
#print axioms Paper7.DegreeThreeHamiltonian.XorGraph.original_signal
