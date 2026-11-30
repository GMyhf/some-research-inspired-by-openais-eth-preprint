import Paper7.NativeBarrierRootFamily
import Paper7.NativePublicNumberArithmetic

/-! All numerical parameters of the original barrier family are computed
from the unary size and the actual switches. No schedule or power table
is supplied as additional input. -/
noncomputable section
namespace Paper7.NativeBarrierFamily.Source
open NativeBarrierRecovery NativeBarrier NativeBarrierGeometry
open NativeDfsControl.Files
open NativePublicNumbers (logarithm_from quotient_from power_from mul add sub scale)

def source (i:Input_):Word:=pair (tally i.1.h) (NativeBarrierSource.switches i.2)

theorem size_file:Prints source (fun i=>tally i.1.h):=
  fst_ (fun i:Input_=>tally i.1.h) (fun i=>NativeBarrierSource.switches i.2)

theorem switches_file:Prints source (fun i=>NativeBarrierSource.switches i.2):=
  snd_ (fun i:Input_=>tally i.1.h) (fun i=>NativeBarrierSource.switches i.2)

theorem square_file:Prints source (fun i=>tally (i.1.h^2)):=by
  apply (mul source (fun i=>i.1.h) (fun i=>i.1.h) size_file size_file).congr
  intro i
  exact congrArg tally (pow_two i.1.h).symm

theorem logarithm_file:Prints source (fun i=>tally (logarithm i.1.h)):=by
  apply logarithm_from source (fun i=>i.1.h^2) _ square_file
  intro i
  have h:=i.1.large
  positivity

theorem share_file:Prints source (fun i=>tally i.1.u):=
  quotient_from source (fun i=>logarithm i.1.h) (fun _=>131072) (fun _=>show 0<(131072:ℕ) from by decide)
    logarithm_file (constant source (tally 131072))

theorem exponent_file:Prints source (fun i=>tally (exponent i.1.h)):=
  scale source 2 (fun i=>i.1.u) share_file

theorem block_fits (i:Input_) : (2:ℕ) ^ (13 * exponent i.1.h) ≤ (i.1.h) ^ 2 := by
  rw [←block_power]
  have small:=twice_block i.1.h i.1.large
  have h:=i.1.large
  nlinarith

theorem block_file:Prints source (fun i=>tally (block i.1.h)):=by
  have printed:=power_from source (fun i=>13*exponent i.1.h) (fun i=>i.1.h^2) block_fits
    (scale source 13 (fun i=>exponent i.1.h) exponent_file) square_file
  exact printed.congr (fun i=>congrArg tally (block_power i.1.h).symm)

theorem copies_file:Prints source (fun i=>tally (copies i.1.h)):=
  quotient_from source (fun i=>i.1.h^2) (fun i=>block i.1.h)
    (fun i=>block_pos i.1.h) square_file block_file

theorem mass_file:Prints source (fun i=>tally (mass i.1.h)):=by
  have printed:=mul source (fun i=>block i.1.h) (fun i=>copies i.1.h) block_file copies_file
  exact printed.congr (fun i=>congrArg tally (mass_value i.1.h).symm)

theorem packet_file:Prints source (fun i=>tally (packet i.1.h)):=
  power_from source (fun i=>exponent i.1.h) (fun i=>i.1.h^2)
    (fun i=>(packet_le_mass i.1).trans (size i.1.h i.1.large).1) exponent_file square_file

theorem precision_file:Prints source (fun i=>tally (precision i.1.h)):=
  add source (fun i=>2*i.1.h) (fun _=>1) (scale source 2 (fun i=>i.1.h) size_file)
    (constant source (tally 1))

theorem coordinates_file:Prints source (fun i=>tally (4*logarithm i.1.h)):=
  scale source 4 (fun i=>logarithm i.1.h) logarithm_file

theorem mesh_numerator_file:Prints source (fun i=>tally (3*mass i.1.h+i.1.u-1)):=
  sub source (fun i=>3*mass i.1.h+i.1.u) (fun _=>1)
    (add source (fun i=>3*mass i.1.h) (fun i=>i.1.u)
      (scale source 3 (fun i=>mass i.1.h) mass_file) share_file)
    (constant source (tally 1))

theorem height_file:Prints source (fun i=>tally (NativeMesh.height (mass i.1.h) i.1.u)):=
  quotient_from source (fun i=>3*mass i.1.h+i.1.u-1) (fun i=>i.1.u)
    (fun i=>i.1.u_positive) mesh_numerator_file share_file

end Paper7.NativeBarrierFamily.Source
#print axioms Paper7.NativeBarrierFamily.Source.height_file
