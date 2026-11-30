import Paper7.GlobalLayoutCatalogWriter
import Paper7.OrdinaryMenuExplicitLinearQuery
import Paper7.OrdinaryMenuRawHostBounds

/-! The original naked sign word and four public address fields suffice
for a complete high digit at every active Hamiltonian permission host.
The same signed file prints the entire nonadaptive list before replies. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.FixedSigns
open NormalBarrier.QuotientRecovery
open LiteralFiles LiteralFiles.Layout LiteralFiles.Layout.RootJob LiteralFiles.Explicit
open OrdinaryMenuDiagonal.PermissionRaw NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints Computes GlobalParityCompleteHost.form GlobalParitySignedHost.raw PermissionDiagonalOrder.total
private abbrev three : 3≤3 := by decide
abbrev Host:={j:OrdinaryMenuDiagonal.PermissionRaw.Job // minimum 3≤lam (formula j)}

private def ofFormula (p:Formula) (occ:∀v,Fintype.card (CNFCloning.Fiber p.F v)≤3) (large:minimum 3≤lam p):RootJob 3:=
  ⟨layoutOf p 3 three occ ((Nat.le_max_left _ _).trans large),occ,large⟩
def root (a:Host):RootJob 3:=ofFormula (formula a.val) (OrdinaryMenuDiagonal.PermissionRaw.occurrences a.val) a.property

theorem root_formula (a:Host):(root a).l.p=formula a.val:=rfl

attribute [local irreducible] root

def file (a:Host):=OrdinaryMenuDiagonal.PermissionRaw.source a.val

theorem declared : Prints file (RootJob.raw∘root):=
  (OrdinaryMenuDiagonal.PermissionRaw.declared.reindex (Subtype.val:Host→OrdinaryMenuDiagonal.PermissionRaw.Job)).congr
    (fun a=>congrArg LiteralFiles.source (root_formula a).symm)

def points (a:Host):=volume three (root a)
abbrev Query:=At points
def group_ (q:Query):Group three:=blockOf three ⟨root q.1,q.2⟩
def address_ (q:Query):=Explicit.address (file q.1) (Explicit.Linear.node three (group_ q))
  (Explicit.Linear.probe three (group_ q)) (Explicit.Linear.coord three (group_ q)) (Explicit.Linear.digit three (group_ q))
def ticket (q:Query):=compact three (group_ q)
def answer (q:Query):=(hit three (group_ q)).answer

theorem expanded : Prints address_ ticket:=
  address_map (declared.reindex (fun q:Query=>q.1))
    (fun q=>Explicit.Linear.node three (group_ q)) (fun q=>Explicit.Linear.probe three (group_ q))
    (fun q=>Explicit.Linear.coord three (group_ q)) (fun q=>Explicit.Linear.digit three (group_ q))

theorem one : ∃K:Files.Word→Bool,Nonempty (CountingLanguage.OneCount K) ∧ ∀q:Query,K (address_ q)=answer q:=by
  obtain ⟨L,⟨one⟩,agrees⟩:=compact_language three
  obtain ⟨K,upper,read⟩:=source_count address_ ticket one expanded
  exact ⟨K,upper,fun q=>(read q).trans (agrees (group_ q))⟩

def batch (a:Host):=List.ofFn (fun i:Fin (points a)=>address_ ⟨a,i⟩)
theorem listed : Prints file (fun a=>FoldFiles.frames (batch a)):=by
  let S:=indexed file points
  let r:=fun q:Query=>(⟨root q.1,q.2⟩:Serial three)
  let rd:=copy S
  have position:Prints S (serial three∘r):=(rd.first.then_ (declared.reindex Sigma.fst)).both rd.second
  have code:Prints S ticket:=position.then_ (((current three).then_ ((compact_file three).reindex (blockOf three))).reindex r)
  have raw:Prints S address_:=((rd.first.both code.first.first.second).both code.first.second).both code.second
  exact GlobalLayout.CatalogWriter.frames (fun a i=>address_ ⟨a,i⟩) (declared.then_ ((total_file three).reindex root)) raw

theorem replies {K:Files.Word→Bool} (ok:∀q:Query,K (address_ q)=answer q) (a:Host):
    (batch a).map K=RootJob.answers three (root a):=by
  rw [batch,RootJob.answers,List.map_ofFn]
  exact congrArg List.ofFn (funext (fun i=>ok ⟨a,i⟩))
theorem high_interval (q:Query):
    (root q.1).l.M/16≤(hit three (group_ q)).digit.val ∧
      (hit three (group_ q)).digit.val<(hit three (group_ q)).c.a.native.d.w:=
  ⟨Nat.le_add_left (cutoff_ (root q.1)) (localPair three (group_ q)).2.val,(hit three (group_ q)).digit.isLt⟩

theorem enumerated (a:Host) (q:Group three) (original:q.1.1=root a):
    ∃p:Query,p.1=a ∧ group_ p=q:=by
  rcases q with ⟨⟨j,t⟩,k⟩
  change j=root a at original
  subst j
  let g:Group three:=⟨⟨root a,t⟩,k⟩
  exact ⟨⟨a,(serialOf three g).2⟩,rfl,roundtrip three g⟩

theorem all_addresses (a:Host) (z:High_ three) (original:z.val.1.1.1.1=root a):
    ∃p:Query,p.1=a ∧ address_ p=Explicit.Linear.fullAddress three (file a) z ∧ answer p=bit_ three z.val:=by
  obtain ⟨p,same,group_eq⟩:=enumerated a (member_ three z) original
  let pack:=fun (v:Host) (q:Group three)=>Explicit.address (file v) (Explicit.Linear.node three q)
    (Explicit.Linear.probe three q) (Explicit.Linear.coord three q) (Explicit.Linear.digit three q)
  exact ⟨p,same,(congrArg₂ pack same group_eq).trans (Explicit.Linear.full_fields three (file a) z),
    (congrArg (fun q:Group three=>(hit three q).answer) group_eq).trans (Explicit.Linear.full_value three z)⟩

theorem size_bound (a:Host) (width:ℕ) (bound:∀i:Fin (many three (root a)),nominal three ⟨root a,i⟩≤width):
    (batch a).length≤(2*2^widthA three (root a))*((root a).l.M*(2^(widthA three (root a)+1)-1)+1)*fieldN (root a)*width:=by
  have same:(batch a).length=(questions three (root a)).length:=by simp only [batch,questions,points,List.length_ofFn]
  exact same.trans_le (listed_bound three (root a) width bound)

#print axioms expanded
#print axioms one
#print axioms listed
#print axioms enumerated
#print axioms all_addresses
#print axioms high_interval
#print axioms size_bound
end Paper7.OrdinaryMenuPublic.FixedSigns
