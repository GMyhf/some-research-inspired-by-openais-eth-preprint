import NativeDispatcher
import NativeEvaluatorClock

/-! Same physical execution: row dispatcher inside the direct contractor
then the Lucas reader. The reply never appears among input bytes. -/
noncomputable section
namespace Paper7.DiagonalCompose
open NativeDfsControl.Files NativeDfsActive.Direct
open CircuitLanguages Preparation ReductionLanguages
open DefinitionalCNF
open CP131.DiagonalRaw

def printedRow (h : Problem) (v : Dispatch.Star h) : List Bool :=
  NativeBinary.encode h.g.p
    (h.entry v.2 (NativeDfsLeaf.OwnerFile.Query.mk h.geom v.1 v.2).ports 0)

theorem exact_direct_lucas {A : Type} (n : A→Nat)
    (h : A→Problem) (F : (i : A)→CNF (Fin (n i)))
    (rank p H dt L : A→Nat) (full : A→Bool) (raw : A→List Bool)
    (frontend : Prints raw (fun i=>pair (h i).source
      (diagonalHeader (F i) (p i) (H i) (dt i) (full i)).bytes))
    (row : Prints (fun z : Dispatch.StarAt h=>Dispatch.request (h z.1) z.2)
      (fun z=>printedRow (h z.1) z.2))
    (cap : ∀i z,(Dispatch.request (h i) z).length≤L i)
    (exactOrder : ∀i, NativeBackend.Matches (h i) (F i) (rank i) (p i) (H i) (dt i) (full i)) :
    ∃Z : Decider, ∃q : Fin Z.k, ∃c a C e U u V v : Nat, ∀i,
      let w := diagonalHeader (F i) (p i) (H i) (dt i) (full i)
      let P := U*((raw i).length+1)^u
      let Q := V*((pair (h i).source w.bytes).length+w.p+1)^v
      let T := c*(L i+1)^a
      let W := C*((h i).source.length+1)^e+256*T
      ∃t ≤ P+1+Q+NativeBackend.fee C e (h i) T,
      NativeDfsControl.FileCall.Returns Z q (Fields.word (raw i)) (Fields.word (diagonalCountBits (F i)))
        t (max P (Q+W)) := by
  obtain ⟨M,m,c,a,legal⟩:=Dispatch.valid_from_print h
    (fun i=>(exactOrder i).2.1) row (fun _=>rfl)
  obtain ⟨D,d,C,e,direct⟩:=direct_with_space M m
  let T := fun i=>c*(L i+1)^a
  let time := fun i=>NativeBackend.fee C e (h i) (T i)
  let space := fun i=>C*((h i).source.length+1)^e+256*T i
  have backend : ∀i, ∃t≤time i,
      let w := diagonalHeader (F i) (p i) (H i) (dt i) (full i)
      NativeDfsControl.FileCall.Returns D d (Fields.word ((h i).source))
        (Fields.word (NativeBinary.encode w.p
          (diagonalWord (F i) (rank i) (p i) (H i) (dt i) (full i)))) t (space i) := by
    intro i
    have rows := legal i (L i) (cap i)
    obtain ⟨t,ht,run_⟩:=direct (h i) (F i) (rank i) (p i) (H i) (dt i)
      (T i) (T i) (full i) rows (exactOrder i)
    rw [package_reply_matches] at run_
    exact ⟨t,ht,run_⟩
  let w := fun i=>diagonalHeader (F i) (p i) (H i) (dt i) (full i)
  let value := fun i=>diagonalWord (F i) (rank i) (p i) (H i) (dt i) (full i)
  obtain ⟨Z,q,U,u,V,v,run_⟩:=from_joint_frontend raw (fun i=>(h i).source)
    (fun i=>diagonalCountBits (F i)) w value frontend D d
  refine ⟨Z,q,c,a,C,e,U,u,V,v,?_⟩
  intro i
  obtain ⟨t,ht,bk⟩:=backend i
  obtain ⟨s,hs,done_⟩:=run_ i t (space i) bk
    (reader_value (F i) (rank i) (p i) (H i) (dt i) (full i))
  have len : (NativeBinary.encode (w i).p (value i)).length=(w i).p :=
    NativeBinary.encode_length _
  simp only [len] at hs done_
  exact ⟨s,hs.trans (Nat.add_le_add_left ht _),done_⟩

#print axioms exact_direct_lucas
end Paper7.DiagonalCompose
