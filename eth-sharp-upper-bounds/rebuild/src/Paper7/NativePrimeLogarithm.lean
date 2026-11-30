import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

/-! The small-prime search in D2 is an actual bounded search. Powers are
reduced after each multiplication; generators and logarithms are the first
successful entries of the stated finite lists. -/
namespace Paper7.NativePrimeLogarithm

def power (q g:ℕ):ℕ→ℕ
  | 0=>1%q
  | t+1=>(power q g t*g)%q

theorem power_mod (q g t:ℕ):power q g t=g^t%q:=by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [power,ih,pow_succ,Nat.mod_mul_mod]

theorem power_small (q g t:ℕ) (pos:0<q):power q g t<q:=by
  rw [power_mod];exact Nat.mod_lt _ pos

def covers (q g:ℕ):Bool:=(List.range (q-1)).all fun a=>
  (List.range (q-1)).any fun e=>decide (power q g e=a+1)

theorem covered (q g:ℕ):covers q g=true ↔ ∀a,0<a→a<q→∃e<q-1,power q g e=a:=by
  simp only [covers,List.all_eq_true,List.mem_range,List.any_eq_true,decide_eq_true_eq]
  constructor
  · intro h a pos small
    obtain ⟨e,he,eq⟩:=h (a-1) (by omega)
    exact ⟨e,he,by simpa only [Nat.sub_add_cancel (by omega:1≤a)] using eq⟩
  · intro h a ha
    exact h (a+1) (by omega) (by omega)

theorem exists_generator (q:ℕ) (prime:q.Prime):∃g,0<g ∧ g<q ∧ covers q g=true:=by
  letI:Fact q.Prime:=⟨prime⟩
  obtain ⟨u,all_⟩:=IsCyclic.exists_monoid_generator (α:=(ZMod q)ˣ)
  let g:ℕ:=(u:ZMod q).val
  have gv:(g:ZMod q)=(u:ZMod q):=ZMod.natCast_zmod_val _
  have pos:0<g:=by
    by_contra no
    have gz:g=0:=by omega
    exact u.ne_zero (by rw [←gv,gz,Nat.cast_zero])
  have bound:g<q:=ZMod.val_lt _
  refine ⟨g,pos,bound,(covered q g).mpr ?_⟩
  intro a ha aq
  have an:(a:ZMod q)≠0:=by
    intro eq
    have:=congrArg ZMod.val eq
    rw [ZMod.val_cast_of_lt aq,ZMod.val_zero] at this
    omega
  let x: (ZMod q)ˣ:=Units.mk0 (a:ZMod q) an
  obtain ⟨t,ht⟩:=all_ x
  have cyc:u^(t%(q-1))=x:=by
    rw [←ZMod.card_units q,pow_mod_card]
    exact ht
  refine ⟨t%(q-1),Nat.mod_lt _ (by have:=prime.two_le;omega),?_⟩
  have h:(g:ZMod q)^(t%(q-1))=(a:ZMod q):=by
    rw [gv]
    exact congrArg (fun z:(ZMod q)ˣ=>(z:ZMod q)) cyc
  have hv:=congrArg ZMod.val h
  rw [←Nat.cast_pow,ZMod.val_natCast,ZMod.val_cast_of_lt aq] at hv
  exact (power_mod ..).trans hv

def acceptable (q g:ℕ):Bool:=decide (0<g) && covers q g
def generator (q:ℕ):ℕ:=((List.range q).find? (acceptable q)).getD 0

theorem generator_ok (q:ℕ) (prime:q.Prime):
    0<generator q ∧ generator q<q ∧ covers q (generator q)=true:=by
  obtain ⟨g,hg,gq,cover⟩:=exists_generator q prime
  have some_:((List.range q).find? (acceptable q)).isSome:=List.find?_isSome.mpr
    ⟨g,List.mem_range.mpr gq,by simp [acceptable,hg,cover]⟩
  cases h:(List.range q).find? (acceptable q) with
  | none=>simp [h] at some_
  | some v=>
    have valid:=List.find?_some h
    have member:=List.mem_of_find?_eq_some h
    simp only [acceptable,Bool.and_eq_true,decide_eq_true_eq] at valid
    simpa only [generator,h,Option.getD_some] using
      And.intro valid.1 (And.intro (List.mem_range.mp member) valid.2)

def logarithm (q g a:ℕ):ℕ:=((List.range (q-1)).find? (fun e=>decide (power q g e=a))).getD 0

theorem logarithm_ok (q g a:ℕ) (cover:covers q g=true) (pos:0<a) (small:a<q):
    logarithm q g a<q-1 ∧ power q g (logarithm q g a)=a:=by
  obtain ⟨e,he,eq⟩:=(covered q g).mp cover a pos small
  have some_:((List.range (q-1)).find? (fun e=>decide (power q g e=a))).isSome:=
    List.find?_isSome.mpr ⟨e,List.mem_range.mpr he,by simp [eq]⟩
  cases h:(List.range (q-1)).find? (fun e=>decide (power q g e=a)) with
  | none=>simp [h] at some_
  | some v=>
    have raw:=List.find?_some h
    have yes:power q g v=a:=of_decide_eq_true raw
    have mem:=List.mem_of_find?_eq_some h
    simpa only [logarithm,h,Option.getD_some] using And.intro (List.mem_range.mp mem) yes

end Paper7.NativePrimeLogarithm
#print axioms Paper7.NativePrimeLogarithm.exists_generator
#print axioms Paper7.NativePrimeLogarithm.generator_ok
#print axioms Paper7.NativePrimeLogarithm.logarithm_ok
