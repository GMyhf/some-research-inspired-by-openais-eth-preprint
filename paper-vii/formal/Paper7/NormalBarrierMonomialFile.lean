import Paper7.NormalBarrierBucketFile
import Paper7.NormalBarrierFieldCoordinates
import Paper7.NativeDfsRootBaseRing

/-! A root weight V^a is prepared as its complete literal auxiliary
register: one bit at V-position a and U-position zero. Its construction
reads only the public dimension fields and the bounded exponent. -/
noncomputable section
namespace Paper7.NormalBarrier.Isolation.MonomialFile
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical NativeDfsLeaf NativeDfsLeaf.RingFiles NativeDfsLagrange.Original
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionJetRingRegisters
open scoped BigOperators Polynomial Classical

structure Input where
  scale : ℕ
  ell : ℕ
  power : ℕ
  inside : power<ell
def Input.e (a : Input) := PermissionModulusSchedule.degree a.scale
def Input.source (a : Input) : Word:=pair (tally a.e) (pair (tally a.ell) (tally a.power))
def Input.coefficient (a : Input) (j : ℕ) : FinitePrecision.Word 1:=if j=a.power then 1 else 0
def Input.lift (a : Input) := RootWord.lift (PermissionModulusLift.lifted a.scale) 1 a.ell a.coefficient
def Input.bits (a : Input) : Word:=List.ofFn (fun j:Fin (a.ell*a.e)=>decide (j.val=a.power*a.e))

theorem basis_polynomial (a : Input) :
    JetEntrances.representative (fun j:Fin a.ell=>a.coefficient j.val)=(Polynomial.X:Polynomial (FinitePrecision.Word 1))^a.power := by
  letI : Nontrivial (FinitePrecision.Word 1) := by change Nontrivial (ZMod 2); infer_instance
  unfold JetEntrances.representative
  rw [Finset.sum_eq_single (⟨a.power,a.inside⟩:Fin a.ell)]
  · simp [Input.coefficient,Polynomial.monomial_one_right_eq_X_pow]
  · intro j _ ne
    have unequal:j.val≠a.power:=fun eq_=>ne (Fin.ext eq_)
    simp [Input.coefficient,unequal]
  · simp

theorem embedding (a : Input) :
    RootWord.embedding (PermissionModulusLift.lifted a.scale) 1 a.ell (generator a.ell^a.power)=a.lift := by
  have input_:RootWord.input 1 a.ell a.coefficient=generator a.ell^a.power := by
    rw [RootWord.input,basis_polynomial]
    exact map_pow _ _ _
  rw [←input_,RootWord.input_lift]
  rfl

theorem position (a : Input) (j : ℕ) : j=a.power*a.e ↔ j%a.e=0 ∧ j/a.e=a.power := by
  have pos:0<a.e:=(PermissionModulusSchedule.capacity a.scale).2.2.1
  constructor
  · intro eq_;rw [eq_,Nat.mul_mod_left,Nat.mul_div_cancel _ pos];simp
  · rintro ⟨low,high⟩
    have h:=Nat.mod_add_div j a.e
    rw [low,high,Nat.zero_add,Nat.mul_comm a.e a.power] at h
    exact h.symm

theorem cell (a : Input) (j : Fin (a.ell*a.e)) :
    NativeBinary.encode 1 (array (PermissionModulusLift.lifted a.scale) (PermissionModulusLift.monic a.scale)
      (real_degree a.scale) a.lift (j.val/a.e) (j.val%a.e))=[decide (j.val=a.power*a.e)] := by
  have pos:0<a.e:=(PermissionModulusSchedule.capacity a.scale).2.2.1
  let v:Fin a.ell:=⟨j.val/a.e,(Nat.div_lt_iff_lt_mul pos).mpr j.isLt⟩
  let u:Fin (n0 a.scale+1):=⟨j.val%a.e,by rw [←dim];exact Nat.mod_lt _ pos⟩
  have coordinate:=RootWord.entry (PermissionModulusLift.lifted a.scale) (PermissionModulusLift.monic a.scale)
    (real_degree a.scale) 1 a.ell a.coefficient v u
  change array _ _ _ a.lift (j.val/a.e) (j.val%a.e)=_ at coordinate
  rw [coordinate]
  simp only [ZMod.natCast_zmod_val]
  have equal:(if u.val=0 then a.coefficient v.val else 0)=
      NativeDfsExtension.literal (decide (j.val=a.power*a.e)) := by
    change (if j.val%a.e=0 then (if j.val/a.e=a.power then (1:FinitePrecision.Word 1) else 0) else 0)=_
    have pos_:=position a j.val
    by_cases low:j.val%a.e=0 <;>by_cases high:j.val/a.e=a.power <;>
      simp [pos_,low,high,NativeDfsExtension.literal]
  rw [equal,NativeDfsExtension.unit_byte]

theorem full_word (a : Input) : block a.scale 1 a.ell a.lift=a.bits := by
  unfold block PermissionCoordinateInput.xBlock PermissionCoordinateInput.words Input.bits
  change (List.range (a.ell*a.e)).flatMap _=_
  rw [←List.map_coe_finRange,List.flatMap_map,List.ofFn_eq_map,List.map_eq_flatMap]
  apply List.flatMap_congr
  intro j _
  exact cell a j

theorem printed : Prints Input.source (fun a=>block a.scale 1 a.ell a.lift) := by
  let s:=Input.source
  have e:Num s Input.e:=(copy s).first
  have ell:Num s Input.ell:=(copy s).second.first
  have pow_:Num s Input.power:=(copy s).second.second
  have count_:=Capped.totalize (MainUniform.Numbers.mul ell.computes e.computes)
  have where_:=Capped.totalize (MainUniform.Numbers.mul pow_.computes e.computes)
  let key:=indexed s (fun a=>a.ell*a.e)
  have chosen:Flag key (fun z=>decide (z.2.val=z.1.power*z.1.e)):=
    BucketFile.equal_numbers (copy key).second ((copy key).first.then_ (where_.reindex Sigma.fst))
  apply (vector s (fun a=>a.ell*a.e) (fun a j=>decide (j.val=a.power*a.e)) count_ chosen).congr
  intro a
  exact (full_word a).symm

end Paper7.NormalBarrier.Isolation.MonomialFile
#print axioms Paper7.NormalBarrier.Isolation.MonomialFile.embedding
#print axioms Paper7.NormalBarrier.Isolation.MonomialFile.printed
