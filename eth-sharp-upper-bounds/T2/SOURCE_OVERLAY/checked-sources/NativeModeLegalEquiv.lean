import NativeModeFibre

set_option autoImplicit false
namespace SharpETH.Compact
open Paper7
open ChoiceWord FinitePrecision

theorem accepted_port_reencode {n d : Nat} {bits : List Bool}
    {w : ChoiceWord n d} (h : decodePorts n d bits=some w) :
    encodePorts w=bits := by
  have width : bits.length=Nat.clog 2 (n.choose d) := by
    by_contra hne
    have z := (rejected_ports_iff n d bits).mpr (Or.inl hne)
    rw [h] at z
    contradiction
  have exactRank : unrank n d (lowNum bits)=some w := by
    simpa only [decodePorts,binomial_eq_choose,width,if_true,fast_same] using h
  have rw_ := rank_of_unrank exactRank
  simp only [encodePorts,binomial_eq_choose,rank_fast_same,rw_,←width,lowBits_lowNum]

noncomputable def legal_port_equiv (n d : Nat) :
    ChoiceWord n d ≃ {bits : List Bool // (decodePorts n d bits).isSome} :=
  Equiv.ofBijective (fun w => ⟨encodePorts w,by rw [decode_ports_encode];rfl⟩) (by
    constructor
    · intro u v h
      apply Option.some.inj
      simpa only [decode_ports_encode] using congrArg (decodePorts n d) (congrArg Subtype.val h)
    · intro q
      cases e : decodePorts n d q.val with
      | none =>
        have hq := q.property
        rw [e] at hq
        contradiction
      | some u => exact ⟨u,Subtype.ext (accepted_port_reencode e)⟩)

/-- Every ordered exact-degree support word is a unique constructor word,
independently of the physical address rank that encodes it. -/
theorem exists_choice_bits (bs : List Bool) :
    ∃ w : ChoiceWord bs.length (bs.count true), w.bits=bs := by
  induction bs with
  | nil => exact ⟨.nil,rfl⟩
  | cons b bs ih =>
    obtain ⟨w,hw⟩ := ih
    cases b with
    | false =>
      have z : ∃ w' : ChoiceWord (bs.length+1) (bs.count true), w'.bits=false::bs :=
        ⟨w.skip,congrArg (List.cons false) hw⟩
      simpa using z
    | true =>
      have z : ∃ w' : ChoiceWord (bs.length+1) (bs.count true+1), w'.bits=true::bs :=
        ⟨w.take,congrArg (List.cons true) hw⟩
      have hc : (true :: bs).count true = bs.count true+1 := List.count_cons_self
      rw [List.length_cons, hc]
      exact z

theorem exact_choice_bits {n d : Nat} (bs : List Bool)
    (hn : bs.length=n) (hd : bs.count true=d) :
    ∃ w : ChoiceWord n d, w.bits=bs := by
  subst n
  subst d
  exact exists_choice_bits bs

#print axioms exists_choice_bits
#print axioms exact_choice_bits
#print axioms accepted_port_reencode
#print axioms legal_port_equiv
end SharpETH.Compact


