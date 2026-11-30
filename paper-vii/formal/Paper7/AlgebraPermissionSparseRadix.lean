import Paper7.AlgebraPermissionSparseTrie
import Paper7.FinitePrecisionPromisePID
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! Successive digits from the residue representatives of the scalar ring.
Agreement on an actual trie path is exactly congruence to its full depth. -/
namespace Paper7.SparseRadix
open Finset SparseTrie
variable {R D S:Type} [CommRing R] [IsDomain R] {π:R}

structure Digits (π:R) (D:Type) where
  repr:D→R
  cover:∀z:R,∃d,π∣z-repr d
  separate:∀a b,π∣repr a-repr b→a=b

variable (sys:Digits π D)
noncomputable def head (z:R):D:=(sys.cover z).choose
noncomputable def tail (z:R):R:=(sys.cover z).choose_spec.choose
omit [IsDomain R] in
theorem expand (z:R):z=sys.repr (head sys z)+π*tail sys z:=by
  have h:=(sys.cover z).choose_spec.choose_spec
  dsimp only [head,tail];linear_combination h

omit [IsDomain R] in
theorem first (x y:R):head sys x=head sys y ↔ π∣x-y:=by
  constructor
  · intro e
    exact ⟨tail sys x-tail sys y,by
      calc x-y= (sys.repr (head sys x)+π*tail sys x)-(sys.repr (head sys y)+π*tail sys y):=congrArg₂ (·-·) (expand sys x) (expand sys y)
           _= _:=by rw [e];ring⟩
  · intro h
    apply sys.separate
    have h' := dvd_sub h (dvd_mul_right π (tail sys x-tail sys y))
    convert h' using 1
    linear_combination -(expand sys x)+(expand sys y)

theorem step (nz:π≠0) (n:ℕ) (x y:R):π^(n+1)∣x-y ↔
    head sys x=head sys y ∧ π^n∣tail sys x-tail sys y:=by
  have diff (e:head sys x=head sys y):x-y=π*(tail sys x-tail sys y):=by
    calc
      _=(sys.repr (head sys x)+π*tail sys x)-(sys.repr (head sys y)+π*tail sys y):=congrArg₂ (·-·) (expand sys x) (expand sys y)
      _=_:=by rw [e];ring
  constructor
  · intro h
    have eq_:=(first sys x y).mpr ((dvd_pow_self π (by omega:n+1≠0)).trans h)
    exact ⟨eq_,(mul_dvd_mul_iff_left nz).mp (by simpa only [pow_succ',←diff eq_] using h)⟩
  · rintro ⟨eq_,h⟩;rw [diff eq_,pow_succ'];exact mul_dvd_mul_left _ h

noncomputable def atDepth (z:R):ℕ→R
  | 0=>z
  | n+1=>tail sys (atDepth z n)

noncomputable def digit (z:S→R) (s:S) (n:ℕ):D:=head sys (atDepth sys (z s) n)

theorem path_congruence (nz:π≠0) (z:S→R) (s t:S) (w:List D) (l:ℕ)
    (seen:Agrees (digit sys z) s l w):
    Agrees (digit sys z) t l w ↔ π^w.length∣atDepth sys (z s) l-atDepth sys (z t) l:=by
  induction w generalizing l with
  | nil=>simp [Agrees]
  | cons d w ih=>
    change digit sys z s l=d ∧ _ at seen
    rw [List.length_cons,step sys nz]
    change (digit sys z t l=d ∧ _) ↔ (digit sys z s l=digit sys z t l ∧ _)
    rw [ih (l+1) seen.2,seen.1]
    exact and_congr eq_comm Iff.rfl

noncomputable def binary:Digits (2:TruncatedProbeMenu.Base) (Fin 2) where
  repr d:=(d.val:TruncatedProbeMenu.Base)
  cover z:=by
    let r:=TruncatedProbeMenu.reduce 1 z
    refine ⟨⟨r.val,by simpa using ZMod.val_lt r⟩,?_⟩
    rw [←pow_one (2:TruncatedProbeMenu.Base),←PromisePrecision.reduce_zero_iff,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
  separate a b:=by
    intro h
    rw [←pow_one (2:TruncatedProbeMenu.Base),←PromisePrecision.reduce_zero_iff,map_sub,map_natCast,map_natCast,sub_eq_zero] at h
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (show a.val<2^1 from a.isLt),ZMod.val_natCast_of_lt (show b.val<2^1 from b.isLt)] using congrArg ZMod.val h

#print axioms step
#print axioms path_congruence
#print axioms binary
end Paper7.SparseRadix
