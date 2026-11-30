import Paper7.CountingBitResult
import Paper7.CountingBitCost
import Paper7.CircuitOracleRelativeCounts

/-! The same true binary oracle-machine protocol applies to ordinary
and same-oracle accepting-path counts. The order of quantifiers fixes
the device and polynomial before every raw input. -/
namespace Paper7.CircuitLanguages.Relativized.CountBits
open ReductionLanguages Counter

theorem uniform (f : Input→ℕ) (m : ℕ) (fits : ∀x : Input,f x<2^((x.1+2)^m+1)):
    ∃C e : ℕ,∀x : Input,∃t≤C*(x.1+1)^e,
      let S:=(Driver.machine m).execute (oracle f) 0 ((Driver.machine m).initial x) t
      (Driver.machine m).command S=.halt ∧ S.head (Fin.last (Streams.T 13))=((x.1+2)^m+1:ℕ) ∧
      ∀z b,S.tape (Fin.last (Streams.T 13)) z b=
        RawWriter.sourceCell (Fields.word (CircuitEncoding.Code.field ((x.1+2)^m+1) (f x))) z b:=by
  obtain ⟨C,e,bound⟩:=Driver.polynomial m
  refine ⟨C,e,?_⟩;intro x
  obtain ⟨t,ht,stop,head,bytes⟩:=Driver.complete m x f (fits x)
  exact ⟨t,ht.trans ((Driver.fee_bound m x).trans (bound x.1)),stop,head,bytes⟩

theorem ordinary (f : Input→ℕ) (sharp : SharpP f):
    ∃m C e : ℕ,∀x : Input,∃t≤C*(x.1+1)^e,
      let S:=(Driver.machine m).execute (oracle f) 0 ((Driver.machine m).initial x) t
      (Driver.machine m).command S=.halt ∧ S.head (Fin.last (Streams.T 13))=((x.1+2)^m+1:ℕ) ∧
      ∀z b,S.tape (Fin.last (Streams.T 13)) z b=
        RawWriter.sourceCell (Fields.word (CircuitEncoding.Code.field ((x.1+2)^m+1) (f x))) z b:=by
  obtain ⟨m,fit⟩:=sharp_bound f sharp
  obtain ⟨C,e,done_⟩:=uniform f m fit
  exact ⟨m,C,e,done_⟩

theorem relative_bound (A : Word→Bool) (f : Input→ℕ) (sharp : Complexity.SharpP A f):
    ∃m : ℕ,∀x : Input,f x<2^((x.1+2)^m+1):=by
  obtain ⟨V,c,d,same⟩:=sharp
  refine ⟨c+d,?_⟩;intro x
  have count : Complexity.paths V c d x≤2^(c*(x.1+1)^d):=by
    classical
    exact (Nat.card_le_card_of_injective
      (Subtype.val : {y : Fin (c*(x.1+1)^d)→Bool // Complexity.Accept A V.device (pair x y)}→_)
      Subtype.val_injective).trans_eq (by simp)
  have coefficient : c≤(x.1+2)^c:=Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)
  have power : c*(x.1+1)^d≤(x.1+2)^(c+d):=by
    rw [pow_add];exact Nat.mul_le_mul coefficient (Nat.pow_le_pow_left (by omega) d)
  rw [same]
  exact count.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem relative (A : Word→Bool) (f : Input→ℕ) (sharp : Complexity.SharpP A f):
    ∃m C e : ℕ,∀x : Input,∃t≤C*(x.1+1)^e,
      let S:=(Driver.machine m).execute (oracle f) 0 ((Driver.machine m).initial x) t
      (Driver.machine m).command S=.halt ∧ S.head (Fin.last (Streams.T 13))=((x.1+2)^m+1:ℕ) ∧
      ∀z b,S.tape (Fin.last (Streams.T 13)) z b=
        RawWriter.sourceCell (Fields.word (CircuitEncoding.Code.field ((x.1+2)^m+1) (f x))) z b:=by
  obtain ⟨m,fit⟩:=relative_bound A f sharp
  obtain ⟨C,e,done_⟩:=uniform f m fit
  exact ⟨m,C,e,done_⟩

#print axioms ordinary
#print axioms relative
end Paper7.CircuitLanguages.Relativized.CountBits
