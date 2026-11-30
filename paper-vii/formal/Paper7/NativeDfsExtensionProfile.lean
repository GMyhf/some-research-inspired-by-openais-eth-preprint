import Paper7.NativeDfsExtensionBirth
import Paper7.NativeDfsComparedFields

/-! A monic modulus selected once is carried by its actual low coefficients.
The same raw bits furnish the polynomial's operand at every later precision.
Reframing the coefficients performs no further irreducibility search. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.FrozenInput
open NativeBinary PermissionCoordinateInput PermissionJetRingRegisters PermissionCompanionPolynomial
open CircuitLanguages CircuitLanguages.Preparation
open scoped Polynomial
attribute [local irreducible] Prints

structure BinaryProfile extends Profile where
  bits : Fin (n+1)→Bool
  origin : ∀i : Fin (n+1),f.coeff i.val=(if bits i then 1 else 0)

abbrev BinaryProfile.bytes (p : BinaryProfile) := List.ofFn p.bits
def literal (b : Bool) : FinitePrecision.Word 1 := if b then 1 else 0

theorem unit_byte (b : Bool) : encode 1 (literal b)=[b] := by cases b <;> decide

theorem original_byte (p : BinaryProfile) :
    data p.toProfile (packWord p.toProfile 1 (literal ∘ p.bits))=p.bytes := by
  rw [encoded]
  change (List.range p.e).flatMap _=_
  change _=List.ofFn p.bits
  rw [List.ofFn_eq_map,List.map_eq_flatMap]
  rw [←List.map_coe_finRange]
  simp only [List.flatMap_map,Function.comp_def]
  apply List.flatMap_congr
  intro j _
  exact (congrArg (encode 1) (pack_coordinates p.toProfile 1 (literal ∘ p.bits) j)).trans (unit_byte _)

def modulus (p : BinaryProfile) (w : ℕ) := words w p.e (fun i=>if h:i<p.e then
  TruncatedProbeMenu.reduce w (PermissionCompanionPolynomial.coeffs p.f ⟨i,h⟩) else 0)

theorem expanded (p : BinaryProfile) (w : ℕ) :
    data p.toProfile (raised p.toProfile w (literal ∘ p.bits))=modulus p w := by
  rw [encoded]
  apply List.flatMap_congr
  intro i hi
  have inside := List.mem_range.mp hi
  dsimp only
  rw [dif_pos inside]
  apply congrArg (encode w)
  change coords p.toProfile (raised p.toProfile w (literal ∘ p.bits)) ⟨i,inside⟩=_
  rw [raised_coordinates]
  change _=TruncatedProbeMenu.reduce w (p.f.coeff i)
  rw [p.origin ⟨i,inside⟩]
  cases h : p.bits ⟨i,inside⟩ with
  | false=>simp [literal,h]
  | true=>simp only [Function.comp_apply,h,literal,if_true,show (1 : FinitePrecision.Word 1).val=1 by decide,Nat.cast_one,map_one]

structure Use where
  field : BinaryProfile
  w : ℕ
  positive : 0<w
def Use.source (u : Use) := pair (tally u.w) u.field.bytes
def Use.birth (u : Use) : Birth := ⟨u.field.toProfile,1,u.w,u.positive,literal ∘ u.field.bits⟩
theorem modulus_file : Prints Use.source (fun u=>modulus u.field u.w) := by
  let dim := fun u : Use=>FrozenInput.params 1 u.w 1 u.field.e
  have w : Prints Use.source (fun u=>tally u.w) := (copy Use.source).first
  have bits : Prints Use.source (fun u=>u.field.bytes) := (copy Use.source).second
  have e : Prints Use.source (fun u=>tally u.field.e) := bits.length_.congr (fun u=>by simp)
  have fields (j : Fin 4) : Prints Use.source (fun u=>tally (dim u j)) := by
    fin_cases j
    · exact constant _ (tally 1)
    · exact w
    · exact constant _ (tally 1)
    · exact e
  let same := fun u : Use=>(original_byte u.field).symm
  have ask : Prints Use.source (Birth.source ∘ Use.birth) := frame Use.source (by decide:4≤252) dim _ fields (bits.congr same)
  exact (ask.then_ (birth_file.reindex Use.birth)).congr (fun u=>expanded u.field u.w)

end Paper7.NativeDfsExtension
