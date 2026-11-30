import Paper7.AlgebraPermissionCycleMonomials

/-! Factorial completion for every arc monomial of a specified degree,
including repeated, incompatible and otherwise impossible prescriptions. -/
namespace Paper7.PermissionMonomialCompletion
open Finset CycleCompletion CopyCuts BalancedFactors PermissionCycleMonomials
open scoped Classical
noncomputable section
variable {N:ℕ}(big:2≤N)
theorem contained {u:Mon N}{f:Tour N}(le:u≤expo big f):u.support⊆arcs big f:=by
  intro e mem;by_contra no
  have hi:=le e
  rw [expo,indicator_apply,if_neg no] at hi
  exact (Finsupp.mem_support_iff.mp mem) (Nat.eq_zero_of_le_zero hi)
theorem squarefree {u:Mon N}{f:Tour N}(le:u≤expo big f):u=indicator u.support:=by
  ext e
  have cap:u e≤1:=(le e).trans (by simp only [at_];split <;> omega)
  rw [indicator_apply]
  by_cases have_:e∈u.support
  · rw [if_pos have_];have nz:=Finsupp.mem_support_iff.mp have_;omega
  · rw [if_neg have_];exact Finsupp.notMem_support_iff.mp have_

private theorem card_bound {X:Type}[Fintype X][DecidableEq X](D:Finset X)(a:X→X)(idx:Fintype (Family D a))(pos:0<D.card):
    @Fintype.card _ idx≤(D.card-1).factorial:=by
  refine le_trans ?_ (CycleCompletion.bound D a pos)
  exact le_of_eq (congrArg (@Fintype.card _) (Subsingleton.elim _ _))

def completions (u:Mon N):Finset (Mon N):=(family big).filter (u≤·)
theorem bound (u:Mon N)(small:u.degree<N):
    (completions big u).card≤(N-u.degree-1).factorial:=by
  let S:=univ.filter (fun f:Tour N=>u≤expo big f)
  have eq:completions big u=S.image (expo big):=by
    ext z;simp only [completions,family,mem_filter,mem_image,mem_univ,true_and,S]
    constructor
    · rintro ⟨⟨f,rfl⟩,le⟩;exact ⟨f,le,rfl⟩
    · rintro ⟨f,le,rfl⟩;exact ⟨⟨f,rfl⟩,le⟩
  rw [eq,card_image_of_injective _ (injective big)]
  by_cases non:S.Nonempty
  · obtain ⟨f,hf⟩:=non
    have below:u≤expo big f:=(mem_filter.mp hf).2
    let tail:Edge N→Fin N:=fun e=>e.val.1
    let D:Finset (Fin N):=(u.support.image tail)ᶜ
    have same:∀e∈u.support,f.val (tail e)=e.val.2:=fun e he=>(includes big f e).mp (contained big below he)
    have distinct:Set.InjOn tail (u.support:Set (Edge N)):=by
      intro e he r hr h;apply Subtype.ext;apply Prod.ext h
      exact (same e he).symm.trans ((congrArg f.val h).trans (same r hr))
    have deg:u.degree=u.support.card:=by
      have law:=congrArg Finsupp.degree (squarefree big below)
      exact law.trans (indicator_degree _)
    have size:D.card=N-u.degree:=by dsimp only [D];rw [card_compl,card_image_of_injOn distinct,Fintype.card_fin,deg]
    let pack (g:↥S):Family D f.val:=⟨g.val,by
      intro v h
      have have_:v∈u.support.image tail:=by simpa [D] using h
      obtain ⟨e,he,rfl⟩:=mem_image.mp have_
      have sub:u≤expo big g.val:=(mem_filter.mp g.property).2
      exact ((includes big g.val e).mp (contained big sub he)).trans (same e he).symm⟩
    have one:Function.Injective pack:=fun a b eq=>Subtype.ext (congrArg (fun z:Family D f.val=>z.val) eq)
    have counted:=Fintype.card_le_of_injective pack one
    rw [Fintype.card_coe] at counted
    have raw:=card_bound D f.val inferInstance (by omega)
    rw [size] at raw
    exact counted.trans raw
  · simp [not_nonempty_iff_eq_empty.mp non]

#print axioms contained
#print axioms squarefree
#print axioms bound
end
end Paper7.PermissionMonomialCompletion
