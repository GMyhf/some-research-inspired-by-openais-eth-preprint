import Paper7.DegreeThreeXorRecover

/-! Parsimonious exclusive-or edge replacement: the two local routes
are uniquely determined, and every ambient Hamiltonian tour contracts. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.XorGraph
open Equiv Equiv.Perm
open scoped Classical
variable {V E:Type}

theorem decode_encode (a b e:E):decode a b (encode a b e)=e:=by
  unfold encode
  split_ifs with ha hb
  · subst e;rfl
  · subst e;rfl
  · rfl

theorem encode_injective (a b:E):Function.Injective (encode a b):=by
  intro e f eq
  simpa only [decode_encode] using congrArg (decode a b) eq

abbrev Choices (G:Graph V E) (a b:E):=(mode:Bool)×{t:G.Tour // Good G a b mode t}

variable [DecidableEq V] [Fintype V]
def build (G:Graph V E) (a b:E) (x:Choices G a b):(graph G a b).Tour:=
  generate G a b x.1 x.2.val x.2.property

theorem build_injective (G:Graph V E) (a b:E):Function.Injective (build G a b):=by
  rintro ⟨m,⟨p,hp⟩⟩ ⟨n,⟨q,hq⟩⟩ eq
  have slot:=congrArg (fun t:(graph G a b).Tour=>t.edge (.inr 2)) eq
  have modes:m=n:=by
    change Sum.inr (internal m 2)=Sum.inr (internal n 2) at slot
    cases m <;>cases n <;>simp [internal] at slot ⊢
  cases modes
  have same:p=q:=by
    apply Graph.Tour.ext
    funext x
    have h:=congrArg (fun t:(graph G a b).Tour=>decode a b (t.edge (.inl x))) eq
    change decode a b (encode a b (p.edge x))=decode a b (encode a b (q.edge x)) at h
    simpa only [decode_encode] using h
  cases same
  rfl

theorem build_surjective (G:Graph V E) (a b:E) (different:a≠b):Function.Surjective (build G a b):=by
  intro t
  rcases routes G a b t with ⟨front,absent⟩|⟨back,absent⟩
  · obtain ⟨p,hp,pa,eq⟩:=Xor.contract_forward t.next t.spanning (G.src a) (G.dst a) front
    exact ⟨⟨true,⟨recover G a b true t p hp pa eq absent,
      recover_good G a b different true t p hp pa eq absent⟩⟩,
      recovered G a b different true t p hp pa eq absent⟩
  · obtain ⟨p,hp,pb,eq⟩:=Xor.contract_backward t.next t.spanning (G.src b) (G.dst b) back
    exact ⟨⟨false,⟨recover G a b false t p hp pb eq absent,
      recover_good G a b different false t p hp pb eq absent⟩⟩,
      recovered G a b different false t p hp pb eq absent⟩

def equivalence (G:Graph V E) (a b:E) (different:a≠b):Choices G a b≃(graph G a b).Tour:=
  Equiv.ofBijective (build G a b) ⟨build_injective G a b,build_surjective G a b different⟩

theorem exact_count (G:Graph V E) (a b:E) (different:a≠b):
    Nat.card (Choices G a b)=Nat.card (graph G a b).Tour:=Nat.card_congr (equivalence G a b different)

theorem retained_used (G:Graph V E) (a b:E) (x:Choices G a b) (e:Retained a b):
    (build G a b x).Uses (.inl e) ↔ x.2.val.Uses e.val:=by
  change encode a b (x.2.val.edge (G.src e.val))=.inl e ↔ x.2.val.edge (G.src e.val)=e.val
  have named:encode a b e.val=.inl e:=by simp [encode,e.property.1,e.property.2]
  rw [←named]
  exact (encode_injective a b).eq_iff

theorem mark_used (G:Graph V E) (a b:E) (x:Choices G a b):
    (build G a b x).Uses (.inr 7) ↔ x.1=true:=by
  change Sum.inr (internal x.1 2)=Sum.inr (7:Fin 14) ↔ x.1=true
  cases x.1 <;>simp [internal]

theorem mark_original (G:Graph V E) (a b:E) (x:Choices G a b):
    (build G a b x).Uses (.inr 7) ↔ x.2.val.Uses a:=by
  rw [mark_used]
  rcases x with ⟨mode,⟨t,good⟩⟩
  cases mode with
  | true=>exact iff_of_true rfl good.1
  | false=>exact iff_of_false Bool.false_ne_true good.2

end Paper7.DegreeThreeHamiltonian.XorGraph
#print axioms Paper7.DegreeThreeHamiltonian.XorGraph.equivalence
#print axioms Paper7.DegreeThreeHamiltonian.XorGraph.mark_original
