import Paper7.OrdinaryMenuOriginalQuerySource
import Paper7.OrdinaryMenuSmallLinearProbe
import Paper7.OrdinaryMenuExplicitLinearQuery

/-! One ordinary counting call for the linear high-bit language on all
original successful source parses and all actual retained positions.
Small physical instances read their own complete numerical probe.
Every large input uses the same ordinary pre- and postprocessors. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.Linear.Original
open Layout Layout.RootJob NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open ParsedCNF
abbrev Small (δ:ℕ):=FiniteRoot.Linear.Q δ (minimum δ)

def smallAddress {δ:ℕ} (w:Files.Word) (z:Small δ):Files.Word:=
  address w (tally z.2.val.1.val.val) (tally z.2.val.2.1.val) (tally z.2.val.2.2.1.val) (tally z.2.val.2.2.2.val)
def SmallCorrect (δ:ℕ) (T:Files.Word→Bool):Prop:=
  ∀(z:Small δ) (w tail:Files.Word),let p:=FiniteRoot.Linear.name z.1
    PermissionIndexedFile.parse w=some (⟨p.n,p.F⟩,tail) → T (smallAddress w z)=FiniteRoot.Linear.value z

variable {δ:ℕ} (three:3≤δ)
def originalAddress (w:Files.Word) (r:Group (δ:=δ) three):Files.Word:=
  address w (node three r) (probe three r) (coord three r) (digit three r)
def LargeCorrect (C e:ℕ) (T:Files.Word→Bool):Prop:=
  ∀(r:Group (δ:=δ) three) (w tail:Files.Word),let p:=body three r
    PermissionIndexedFile.parse w=some (⟨p.n,p.F⟩,tail) → p.n≤C*(w.length+1)^e →
      T (originalAddress three w r)=(hit three r).answer

theorem one_all (C e:ℕ):∃T:Files.Word→Bool,Nonempty (CountingLanguage.OneCount T) ∧
    SmallCorrect δ T ∧ LargeCorrect (δ:=δ) three C e T:=by
  obtain ⟨L,⟨one⟩,exact_⟩:=compact_language (δ:=δ) three
  let A:=FiniteRoot.Linear.Sources δ (minimum δ)
  obtain ⟨T,upper,early,late⟩:=all_sizes (A:=A) FiniteRoot.Linear.name
    (FiniteRoot.Linear.name_injective δ (minimum δ)) FiniteRoot.Linear.shape FiniteRoot.Linear.value
    (minimum δ) (fun a=>a.val.property) one C e
  refine ⟨T,upper,?_,?_⟩
  · intro z w tail _ parsed
    obtain ⟨v,vp,_,bytes⟩:=input_view (FiniteRoot.Linear.name z.1) parsed
    let q:Question:=⟨v,tally z.2.val.1.val.val,tally z.2.val.2.1.val,tally z.2.val.2.2.1.val,tally z.2.val.2.2.2.val⟩
    have got:=early q z (Prod.ext vp rfl)
    exact (congrArg (fun u=>T (smallAddress u z)) bytes).symm.trans got
  · intro r w tail _ parsed cap
    obtain ⟨v,vp,_,bytes⟩:=input_view (body three r) parsed
    let q:Question:=⟨v,node three r,probe three r,coord three r,digit three r⟩
    have large:minimum δ≤lam v.p:=by rw [vp];exact r.1.1.big
    have fit:q.fits C e:=by change v.p.n≤C*((input v).length+1)^e;rw [vp,bytes];exact cap
    have out:q.expanded=compact three r:=by
      change address (LiteralFiles.source v.p) _ _ _ _=_
      rw [vp]
      rfl
    exact ((congrArg (fun u=>T (originalAddress three u r)) bytes).symm.trans (late q large fit)).trans
      ((congrArg L out).trans (exact_ r))

theorem canonical {C e:ℕ} {T:Files.Word→Bool} (read:LargeCorrect (δ:=δ) three C e T)
    (r:Group three) (cap:bounded C e (body three r)):T (query three r)=(hit three r).answer:=
  read r _ [] (by simpa only [List.append_nil] using PermissionIndexedFile.read (body three r).F []) cap

#print axioms one_all
#print axioms canonical
end Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.Linear.Original
