import Paper7.AlgebraPermissionTransferRawSize
import Paper7.AlgebraPermissionTransferReadSource
import Paper7.AlgebraPermissionExposedProbeSource

/-! On the original U2 samples, the standard whole-table interpolator
returns the source CNF count. Its one arithmetic source is bounded
explicitly in h and includes the true sample, target and reply fields. -/
set_option maxHeartbeats 1700000
namespace Paper7.PermissionTransferOriginalMachine
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  DefinitionalCNF CNFCloning ExposureSeats PermissionTransferRank PermissionTransferTables
  PermissionExposedOriginal PermissionExposedGeometry PermissionTransferGramOriginal PermissionTransferCombined
  PermissionTransferReadBudget PermissionTransferReadSource PermissionGaussianCapacity CircuitLanguages ReductionLanguages
open scoped Classical
attribute [local instance] Classical.propDecidable

def src (h:ℕ) (f:Sample h→ℤ):Input:=PermissionTransferRawSize.source (nrow h) (ncol h) (bits h) (row_ h) (target h) (data_ h f)
def width (h:ℕ):=precision (ncol h) (bits h)+1
def read (f:Input→Input) (h:ℕ) (y:Sample h→ℤ):List Bool:=let x:=src h y
  view (NativeBinary.memory (Fields.bits (f x))) (RawFamily.outputBase x+PermissionTransferPacked.output (nrow h) (ncol h) (bits h)) (width h)

theorem file_size (h:ℕ) (y:Sample h→ℤ):(src h y).1≤6000*(h+3)^12:=PermissionTransferRawSize.bound h _ _ _

theorem decoded:∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃C e:ℕ,
    Preparation.PrintsWithin D out f (fun n=>C*(n+1)^e) ∧
    ∀(h count:ℕ) (Y:Sample h→ℤ),count≤2^h→
      sum_ (nrow h) (ncol h) (row_ h) (target h) (data_ h Y)=PermissionTransferCramer.den h*(count:ℤ)→
      read f h Y=encode (width h) (count:Word (width h)):=by
  obtain ⟨D,out,f,C,e,printer,compute⟩:=PermissionTransferPacked.binary_file
  refine ⟨D,out,f,C,e,printer,?_⟩;intro h count Y countSize relation
  let r:=nrow h;let c:=ncol h;let b:=bits h;let A:=row_ h;let V:=target h;let y:=data_ h Y
  have dd:cof r c c A V=PermissionTransferCramer.den h:=PermissionTransferGramOriginal.denominator h
  have zz:sum_ r c A V y=PermissionTransferCramer.den h*(count:ℤ):=relation
  have nz:cof r c c A V≠0:=dd ▸ PermissionTransferCramer.nonzero h
  have div:cof r c c A V∣sum_ r c A V y:=by rw [dd,zz];exact dvd_mul_right ..
  have ds:(cof r c c A V).natAbs<2^precision c b:=dd ▸ den_fit h
  have zs:(sum_ r c A V y).natAbs<2^precision c b:=zz ▸ product_fit h count countSize
  have calc_:=compute r c b A V y (PermissionTransferReadBudget.height h) nz div ds zs
  apply calc_.trans
  change encode (width h) ((sum_ r c A V y/cof r c c A V:ℤ):Word (width h))=_
  rw [dd,zz,Int.mul_ediv_cancel_left _ (PermissionTransferCramer.nonzero h),Int.cast_natCast]

variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V)
local notation "G₀" => CNFCloning.encode F
local notation "h₀" => Fintype.card (Position G₀)
noncomputable abbrev given (three:∀q∈F,q.length≤3)
    (pol:∀u:Sample h₀,Units (PermissionExposedCramer.geometry F three u).slot→Bool) (n p H dt:ℕ):Sample h₀→ℤ:=
  reply G₀ (PermissionExposedCramer.geometry F three) pol n p H dt

theorem cloned (three:∀q∈F,q.length≤3)
    (pol:∀u:Sample h₀,Units (PermissionExposedCramer.geometry F three u).slot→Bool) (n p H dt:ℕ):
    sum_ (nrow h₀) (ncol h₀) (row_ h₀) (target h₀) (data_ h₀ (given F three pol n p H dt))=
      PermissionTransferCramer.den h₀*(Fintype.card {x:V→Bool // Holds F x}:ℤ):=by
  exact (PermissionTransferReadSource.original G₀ (PermissionUniversalSize.positive_occ F) _ pol n p H dt).trans
    (congrArg (fun j:ℕ=>PermissionTransferCramer.den h₀*(j:ℤ)) (Fintype.card_congr (solutionEquiv F)))

theorem count_bound:Fintype.card {x:V→Bool // Holds F x}≤2^h₀:=by
  rw [←Fintype.card_congr (solutionEquiv F)]
  exact models G₀ (PermissionUniversalSize.positive_occ F)

omit F in
theorem ordinary:∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃C e:ℕ,
    Preparation.PrintsWithin D out f (fun n=>C*(n+1)^e) ∧
    ∀(F:CNF V) (three:∀q∈F,q.length≤3) (pol:∀u:Sample (Fintype.card (Position (CNFCloning.encode F))),
      Units (PermissionExposedCramer.geometry F three u).slot→Bool) (n p H dt:ℕ),
      read f (Fintype.card (Position (CNFCloning.encode F))) (given F three pol n p H dt)=
        encode (width (Fintype.card (Position (CNFCloning.encode F)))) (Fintype.card {z:V→Bool // Holds F z}:Word (width (Fintype.card (Position (CNFCloning.encode F))))):=by
  obtain ⟨D,out,f,C,e,printer,compute⟩:=decoded
  refine ⟨D,out,f,C,e,printer,?_⟩;intro F three pol n p H dt
  exact compute _ _ _ (count_bound F) (cloned F three pol n p H dt)

#print axioms decoded
#print axioms cloned
#print axioms ordinary
end Paper7.PermissionTransferOriginalMachine
