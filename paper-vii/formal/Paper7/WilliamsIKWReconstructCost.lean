import Paper7.WilliamsIKWReconstructLanguage

noncomputable section
namespace Paper7.WilliamsIKW.Reconstruction
open NativeDfsControl NativeDfsControl.Files MainUniform CircuitLanguages CircuitLanguages.Preparation
open WilliamsCertificate CircuitEncoding ReductionLanguages
theorem row_size (h:Header):(h.rows).length=h.h*(4*h.m+5):=by
  have len (j:Fin h.h):(Records.box (h.row j)).length=4*h.m+5:=by
    rw [Records.box_bound];simp only [Header.row,NativeDfsLeaf.Product.pair_size,List.length_ofFn,List.length_cons,List.length_nil];omega
  unfold Header.rows Records.serial
  rw [List.length_flatMap,List.map_ofFn]
  have same:((fun a=>List.length (Records.box a))∘h.row)=fun _=>4*h.m+5:=funext len
  rw [same,List.ofFn_const,List.sum_replicate,smul_eq_mul]
def scale (h:Header):ℕ:=h.m+h.Q+h.N+h.h+h.C.gates
def proxy (z:ℕ):ℕ:=
  let w:=(z+1)*(z+1)
  let code:=(w+1)+(z*(6+2*(w+z+3))+4*(w+z+3)+1)
  2*(2*z+(2*z+(2*z+(2*z+(2*code+(2*(z*(4*z+5))+z*(z+1)+1)+1)+1)+1)+1)+1)+1
theorem fixed_fee (h:Header):(fixed h).length≤proxy (scale h):=by
  let z:=scale h
  have qm:h.Q≤z:=by dsimp [z,scale];omega
  have nm:h.m≤z:=by dsimp [z,scale];omega
  have nt:h.N≤z:=by dsimp [z,scale];omega
  have an:h.h≤z:=by dsimp [z,scale];omega
  have ck:h.C.gates≤z:=by dsimp [z,scale];omega
  have b:bits h.Q≤z+1:=Nat.add_le_add_right ((Nat.log2_le_self h.Q).trans qm) 1
  have width:Fiber.Width h.m h.Q≤(z+1)*(z+1):=Nat.mul_le_mul (Nat.add_le_add_right nm 1) b
  have code_:=code_size _ h.C
  simp only [fixed,Header.body,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,List.length_nil,Nat.add_zero,row_size,Header.padding,proxy]
  dsimp only [z] at *
  gcongr;exact code_.trans (by gcongr)
theorem printer_fee:PolyBound proxy:=by
  unfold proxy
  repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul
theorem uniform (collapse:smallCircuits):∃K d:ℕ,∀h:Header,∃C:Circuit (Fin h.m),
    C.gates≤K*(scale h+1)^d ∧ ∀u,C.eval u=true↔decision ⟨h,u⟩:=by
  obtain ⟨A,e,run⟩:=classifier collapse
  have f:PolyBound (fun z=>proxy z+A*(proxy z+z+1)^e):=by
    repeat' first|exact printer_fee|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,d,pay⟩:=f;refine ⟨K,d,?_⟩;intro h;obtain ⟨C,size_,right⟩:=run h
  refine ⟨C,size_.trans ((Nat.add_le_add (fixed_fee h) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ e))).trans (pay (scale h))),right⟩
  have m:h.m≤scale h:=by dsimp [scale];omega
  exact Nat.add_le_add_right (Nat.add_le_add (fixed_fee h) m) 1
end Paper7.WilliamsIKW.Reconstruction
#print axioms Paper7.WilliamsIKW.Reconstruction.uniform
