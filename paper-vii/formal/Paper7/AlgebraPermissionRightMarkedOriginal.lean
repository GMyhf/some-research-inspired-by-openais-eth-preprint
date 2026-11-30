import Paper7.AlgebraPermissionRightMarkedFile
import Paper7.AlgebraPermissionRightWhole
import Paper7.AlgebraPermissionUniversalMarkedInstance

/-! Both actual right-endpoint scopes on the recognizable contradiction
family. A single ordinary bit transducer returns all original count bits
although the complete ordinary Boolean formula has no model. -/
namespace Paper7.PermissionRightMarkedOriginal
open DefinitionalCNF CNFCloning SourceFormula SourceSeats PermissionUniversalSchedule PermissionUniversalMarkedInstance
  PermissionUniversalSoft PermissionUniversalRight CircuitLanguages Preparation ReductionLanguages
open scoped Classical
noncomputable section
def Reads (f:Input→Input):Prop:=∀(a p K N:ℕ) (x:FinitePrecision.Word p) (y:ℤ),0<p → N≤2^a →
    2*((2:ℤ)^K*(y*PermissionRightMarkerFactor.marker a)).natAbs<2^p →
    x=(((2:ℤ)^K*(y*PermissionRightMarkerFactor.marker a):ℤ):FinitePrecision.Word p) →
    Fields.bits (f (PermissionRightMarkedFile.source a p K N x))=BitStream.low (N+1) (y:ZMod (PermissionUniversalDecode.modulus a)).val []
theorem ordinary:∃Q:Decider,∃o:Fin Q.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin Q o f (fun x=>C*(x+1)^e) ∧ Reads f:=PermissionRightMarkedFile.ordinary
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V)
local notation "G" => rows F
local notation "α" => offset F+2
local notation "ct" => Fintype.card {x:V→Bool // Holds F x}

theorem value_ (f:Input→Input) (reads:Reads f) (full:Bool) (rank p H dt:ℕ):
    let P:=width F p H dt
    let K:=if full then M F/2-edges F else M F/128-edges F
    let z:=PermissionRightWhole.value G (label F) (assign F) P full rank
    (∀v,¬Holds G v) ∧ Fields.bits (f (PermissionRightMarkedFile.source α P K (Fintype.card V) z))=
      BitStream.low (Fintype.card V+1) ct [] ∧
      (PermissionRightMarkedFile.source α P K (Fintype.card V) z).1≤(4*P+Fintype.card V)*8:=by
  let P:=width F p H dt
  let K:=PermissionRightWhole.shift G (k:=offset F) (b:=blocks F) full
  let z:=PermissionRightWhole.value G (label F) (assign F) P full rank
  let y:=soft (formula (encode F)) (edge (coeff α))
  let q:=PermissionUniversalDecode.modulus α
  have qpos:0<q:=Nat.succ_pos _
  letI:NeZero q:=⟨qpos.ne'⟩
  have mass_:0<M F:=by dsimp [M,mass];positivity
  have l:=mesh (records F) (edges F)
  have high:8*M F<P:=by dsimp [P,width];nlinarith only [mass_,l.1,Nat.mul_le_mul_left (M F) l.1]
  have price:K=(if full then M F/2-edges F else M F/128-edges F):=by unfold K PermissionRightWhole.shift;rw [size]
  have cols:2*K≤M F:=by rw [price];split <;> omega
  have pkt:=PermissionUniversalSize.packets (label F) (assign F)
  rw [size] at pkt
  have signed_:=PermissionUniversalHeight.signed_height α K (M F) (formula G)
    (PermissionUniversalFormula.boolean_rows G (used (PermissionUniversalSize.positive_occ F))) cols pkt (by omega) mass_
  have pow_:2^(4*M F+1)≤2^P:=Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at pow_
  have factor:soft (formula G) (edge (coeff α))=y*PermissionRightMarkerFactor.marker α:=by
    rw [PermissionUniversalMarkedCNF.factor,PermissionRightMarkerFactor.marker,PermissionUniversalMark.spin]
  rw [factor] at signed_
  have small:2*((2:ℤ)^K*(y*PermissionRightMarkerFactor.marker α)).natAbs<2^P:=by omega
  have nominal:z=(((2:ℤ)^K*(y*PermissionRightMarkerFactor.marker α):ℤ):FinitePrecision.Word P):=by
    dsimp only [z];rw [PermissionRightWhole.value_,factor]
  have card:Fintype.card (Clone F)+1≤2^α:=by
    rw [span];apply le_trans _ l.2.1;dsimp [records];rw [Fintype.card_sum];omega
  have nle:Fintype.card V≤Fintype.card (Clone F):=Fintype.card_le_of_injective (root F) (fun _ _ e=>congrArg Sigma.fst e)
  have orig:=Fintype.card_congr (solutionEquiv F)
  have smallCount:=PermissionUniversalFormula.limit (encode F)
  have large:2^(Fintype.card (Clone F))≤magnitude α:=
    (Nat.pow_le_pow_right (by decide) (by omega:Fintype.card (Clone F)≤2^α-1)).trans (PermissionUniversalDecode.sizes _).1
  have range:ct<q:=by dsimp [q,PermissionUniversalDecode.modulus];omega
  have weight:(y:ZMod q).val=ct:=by
    have yn:=PermissionUniversalDecode.recovers_mod (formula (encode F)) α
    rw [PermissionUniversalFormula.models,orig,Int.cast_natCast] at yn
    change (y:ZMod q)=(ct:ZMod q) at yn
    rw [yn,ZMod.val_natCast,Nat.mod_eq_of_lt range]
  have room:α≤lam F-2:=by have s:=span F;have e:13*a F+4≤lam F:=l.2.2;omega
  have L:2^α≤M F:=(Nat.pow_le_pow_right (by decide) room).trans (by unfold M mass;omega)
  dsimp only;rw [←price]
  refine ⟨PermissionUniversalMarkedCNF.terminal _,(reads α P K _ z y (by omega) (by omega) small nominal).trans (by rw [weight]),?_⟩
  rw [PermissionRightMarkedFile.length _ _ _ _ _ (by omega)];omega

#print axioms value_
end
end Paper7.PermissionRightMarkedOriginal
