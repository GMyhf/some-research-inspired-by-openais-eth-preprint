import Paper7.AlgebraPermissionExposedNamedIncidence
import Paper7.AlgebraPermissionExposedSampleSizes

/-! Either complete probe or distinguished child is evaluated on the
actual compact named query. Its true-width raw file is equal, byte
for byte, to the input expected by the chronological interpolation
machine. Numbers are centered only at the original returned precision. -/
set_option maxHeartbeats 1800000
namespace Paper7.PermissionExposedNamedReply
open FinitePrecision DefinitionalCNF CNFCloning PermissionTransferRank PermissionTransferTables NativeBinary
  PermissionExposedNamedIncidence PermissionExposedRun PermissionExposedGeometry PermissionExposedUsed
  PermissionExposedOrderedReplies PermissionExposedReturnedSource PermissionExposedOrderedRaw
  PermissionExposedPathLetters PermissionExposedPositiveReply PermissionExposedFrameNormalize
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {n:ℕ} (F:CNF (Fin n))
local notation "h" => Fintype.card (Position F)

noncomputable def frameAt (u:Sample h) (g:Geometry (core F u)) (full:Bool) (j p P dt:ℕ):List Bool:=
  let Q:=core F u;let w:=precision Q p P dt;let pol:=fun _:ExposureSeats.Units g.slot=>true
  encode w (if full then probe Q g pol else child Q g pol j)

theorem sample_value (u:Sample h):
    PermissionUniversalSoft.soft (PermissionUniversalSoft.formula (core F u)) PermissionUniversalPath.mat=sample F u:=by
  let G:=trimmed F;let v:=index_ F u
  have eq:=PermissionExposedNamedSoft.value F u PermissionUniversalPath.mat
  apply eq.trans
  exact (PermissionExposedOrderedRows.weighted (PermissionClauseSubdivision.clauseList G (PermissionExposedOriginal.path G v))
    (PermissionExposedOrderedPath.rowIds G (PermissionExposedOriginal.lettersOf G v).length) PermissionUniversalPath.mat).trans
    (PermissionClausePathSource.query G v.1.val v.2.1.val v.2.2.val)

theorem raw_point (u:Sample h) (g:Geometry (core F u)) (full:Bool) (j p P dt:ℕ):
    frameAt F u g full j p P dt=
      let w:=PermissionExposedOracleFrames.widthAt F u p P dt
      encode w (signed h (sample F u):Word w):=by
  let Q:=core F u;let w:=precision Q p P dt;let y:=sample F u
  let pol:=fun _:ExposureSeats.Units g.slot=>true
  have width_:w=PermissionExposedOracleFrames.widthAt F u p P dt:=point_precision F u p P dt
  have vanish:(2:Word w)^w=0:=by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^w)
  have raw_:=PermissionExposedPositiveReply.readings Q g j w (by rw [pow_succ,vanish,zero_mul])
  have sign:(-1:Word w)^(Fintype.card (Position Q))=(-1)^h:=by
    have ord:=PermissionExposedSampleSizes.occurrences F u.1.val u.2.1.val u.2.2.val
    let k:=length u.1.val u.2.1.val u.2.2.val
    have num:Fintype.card (Position Q)=(2*k+1)*h:=(PermissionDiagonalOrder.measured Q).trans
      (ord.trans (congrArg ((2*k+1)*·) (PermissionDiagonalOrder.measured F).symm))
    have parity:(Fintype.card (Position Q))%2=h%2:=by rw [num,show (2*k+1)*h=2*(k*h)+h by ring];omega
    rw [power,power,parity]
  have yval:PermissionUniversalSoft.soft (PermissionUniversalSoft.formula Q) PermissionUniversalPath.mat=y:=sample_value F u
  have scalar:(if full then probe Q g pol else child Q g pol j:Word w)=(signed h y:Word w):=by
    rw [cast_]
    cases full
    · exact raw_.1.trans (congrArg₂ (·*·) sign (congrArg (fun a:ℤ=>(a:Word w)) yval))
    · exact raw_.2.trans (congrArg₂ (·*·) sign (congrArg (fun a:ℤ=>(a:Word w)) yval))
  let enc:=fun t:ℕ=>encode t (signed h y:Word t)
  exact (congrArg (encode w) scalar).trans (congrArg enc width_)

noncomputable def replies (g:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt i:ℕ):List Bool:=
  if hi:i<nrow h then let u:=axes h ⟨i,hi⟩;frameAt F u (g u) (full u) j p P dt else []

theorem file (g:∀u:Sample h,Geometry (core F u)) (g':∀u:Sample h,Geometry (query_ F u))
    (full:Sample h→Bool) (j p P dt i:ℕ):
    replies F g full j p P dt i=PermissionExposedOracleFrames.file F g' full j p P dt i:=by
  by_cases hi:i<nrow h
  · let u:=axes h ⟨i,hi⟩;let w:=PermissionExposedOracleFrames.widthAt F u p P dt
    have original:=PermissionExposedOrderedRaw.raw F u (g' u) j p P dt
    have scalar:PermissionExposedOracleFrames.word F u (g' u) (full u) j p P dt=(signed h (sample F u):Word w):=by
      rw [cast_];unfold PermissionExposedOracleFrames.word;split
      · exact original.2.2.2
      · exact original.2.2.1
    rw [replies,dif_pos hi,PermissionExposedOracleFrames.file,dif_pos hi]
    exact (raw_point F u (g u) (full u) j p P dt).trans (congrArg (encode w) scalar.symm)
  · rw [replies,dif_neg hi,PermissionExposedOracleFrames.file,dif_neg hi]

#print axioms file
end Paper7.PermissionExposedNamedReply
