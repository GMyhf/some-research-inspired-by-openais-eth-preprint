import Paper7.CircuitLanguageResidueSegments

/-! The physical fields, including the outer unary prefix, determine
exactly one short query and its full auxiliary string. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueSpelling
open NativeBinary ResiduePositions ResidueSegments

structure Bundle (s : Shape ℕ) (w : ℕ) where
  a : Fin s.a→Bool
  b : Fin s.b→Bool
  r : Fin s.c→Bool
  y : Fin s.n→Bool
  z : Fin s.n→Bool
  cert : Fin w→Bool
  tail : List Bool

def Bundle.query (u : Bundle s w):=ResidueGrammar.form s.d (List.ofFn u.a) (List.ofFn u.b) (List.ofFn u.r)
def Bundle.proof_ (u : Bundle s w):=List.ofFn u.y++(List.ofFn u.z++(List.ofFn u.cert++u.tail))
def Bundle.pieces (u : Bundle s w):List (List Bool):=
  [Fields.unary (at_ s w).size,Fields.unary s.d,Fields.unary s.a,List.ofFn u.a,Fields.unary s.b,List.ofFn u.b,
   Fields.unary s.c,List.ofFn u.r,List.ofFn u.y,List.ofFn u.z,List.ofFn u.cert,u.tail]

theorem query_size (u : Bundle s w):u.query.length=(at_ s w).size:=
  source_size s w _ _ _ List.length_ofFn List.length_ofFn List.length_ofFn
theorem lengths (u : Bundle s w):u.pieces.map List.length=lens s w u.tail.length:=by
  simp only [Bundle.pieces,lens,List.map_cons,List.map_nil,unary_length,List.length_ofFn]

theorem flat (u : Bundle s w):u.pieces.flatten=bytes u.query u.proof_:=by
  rw [bytes,query_size]
  simp only [Bundle.pieces,Bundle.query,Bundle.proof_,ResidueGrammar.form,ResidueGrammar.sized,
    List.length_ofFn,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]

theorem size (u : Bundle s w):(bytes u.query u.proof_).length=(at_ s w).end_+u.tail.length:=by
  rw [←flat,List.length_flatten,lengths,total]

def grab (raw : ℤ→Bool) (s : Shape ℕ) (w t : ℕ):Bundle s w:=
  let l:=at_ s w
  ⟨ResidueSlices.rawBits raw l.av s.a,ResidueSlices.rawBits raw l.bv s.b,ResidueSlices.rawBits raw l.cv s.c,
   ResidueSlices.rawBits raw l.y s.n,ResidueSlices.rawBits raw l.z s.n,ResidueSlices.rawBits raw l.cert w,view raw l.end_ t⟩

theorem slice (raw : ℤ→Bool) (a h : ℕ) : view raw a h=List.ofFn (ResidueSlices.rawBits raw a h):=view_ofFn .. 

theorem checked (raw : ℤ→Bool) (s : Shape ℕ) (w : ℕ) (u : Bundle s w):
    parts raw 0 (lens s w u.tail.length)=u.pieces ↔
      ResidueHeaders.flag raw s w=true ∧ grab raw s w u.tail.length=u:=by
  cases u
  rw [listing]
  simp only [ResidueHeaders.flag,heads,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,
    ResidueHeaders.Header,grab,Bundle.pieces,Bundle.mk.injEq,List.cons.injEq,and_true,slice,List.ofFn_inj]
  tauto

theorem occurs (q aux : List Bool) (s : Shape ℕ) (w : ℕ) (u : Bundle s w) :
    bytes q aux=bytes u.query u.proof_ ↔
      (bytes q aux).length=(at_ s w).end_+u.tail.length ∧ ResidueHeaders.flag (tape q aux) s w=true ∧
        grab (tape q aux) s w u.tail.length=u:=by
  constructor
  · intro eq
    have same : u.pieces.flatten=bytes q aux:=(flat u).trans eq.symm
    have all_ : view (tape q aux) 0 u.pieces.flatten.length=u.pieces.flatten:=by rw [same];exact full q aux
    have separated_:=separated (tape q aux) 0 u.pieces all_
    rw [lengths] at separated_
    exact ⟨(congrArg List.length eq).trans (size u),(checked ..).mp separated_⟩
  · rintro ⟨len,rest⟩
    have read_ := congrArg List.flatten ((checked ..).mpr rest)
    rw [joined,total,←len,full,flat] at read_
    exact read_

end Paper7.CircuitLanguages.Preparation.ResidueSpelling
#print axioms Paper7.CircuitLanguages.Preparation.ResidueSpelling.occurs

