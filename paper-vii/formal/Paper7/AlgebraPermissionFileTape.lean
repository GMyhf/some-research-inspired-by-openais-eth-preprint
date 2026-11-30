import Paper7.AlgebraPermissionFileSymbols
import Paper7.AlgebraTapeRoot

/-! The whole serialized CNF, with a blank outside the file, supplies
the literal initial tape of the crossing lower bound. -/
namespace Paper7.PermissionFileTape
open OneTape PrivateMessages PermissionFileSymbols PermissionFileLayout PermissionIndexedFile PermissionFilePins
open TapeInput HCPermissions OrdinaryPermissions
open scoped Classical
noncomputable section
variable {n K b:ℕ}(root:Fin (n+1))(rep:TapeInput.Edge n→Fin K)
def data (g:Data n):Input (n+1) K→Bool:=bits (fun _=>true) (fun e j=>CopyCuts.expand rep g (e,j))
def input (g:Data n):List Bool:=file (PhysicalCells.F root (data rep g))
def cell (g:Data n)(p:ℤ):Option Bool:=if 0≤p then (input root rep g)[p.toNat]? else none
def port:TapeInput.Edge n↪Input (n+1) K where
  toFun e:=.inr (e,rep e)
  inj' _ _ h:=congrArg Prod.fst (Sum.inr.inj h)
def loc:TapeInput.Edge n↪ℤ:=
  (port rep).trans ((⟨location (K:=K) root,distinct root⟩:Input (n+1) K↪ℕ).trans
    ⟨Int.ofNat,fun _ _ h=>Int.ofNat_inj.mp h⟩)

theorem at_ (g:Data n)(e:TapeInput.Edge n):cell root rep g (loc root rep e)=some (g e.val):=by
  have pos:0≤loc root rep e:=Int.natCast_nonneg _
  rw [cell,if_pos pos]
  change (file (PhysicalCells.F root (data rep g)))[(location root (.inr (e,rep e)):ℤ).toNat]?=_
  rw [Int.toNat_natCast,read_all]
  simp [data,bits,CopyCuts.expand]

theorem fixed_outside (g:Data n)(p:ℤ)(outside:¬∃e,loc root rep e=p):
    cell root rep g p=cell root rep (fun _=>true) p:=by
  by_cases pos:0≤p
  · simp only [cell,if_pos pos,input,←physical,List.getElem?_map]
    cases h:(symbols (K:=K) root)[p.toNat]? with
    | none=>rfl
    | some t=>cases t with
      | inl b=>rfl
      | inr i=>cases i with
        | inl e=>rfl
        | inr pair=>
          obtain ⟨e,j⟩:=pair
          by_cases chosen:j=rep e
          · subst j
            have where_:=PermissionFileSymbols.where_ root (Sum.inr (e,rep e)) h
            have hit:loc root rep e=p:=(congrArg (fun v:ℕ=>(v:ℤ)) where_.symm).trans (Int.toNat_of_nonneg pos)
            exact False.elim (outside ⟨e,hit⟩)
          · simp [val,data,bits,CopyCuts.expand,chosen]
  · simp [cell,pos]

theorem tape_eq (g:Data n):
    tape (loc root rep) (cell root rep (fun _=>true)) (fun _=>some) g=cell root rep g:=by
  funext p
  by_cases signal:∃e,loc root rep e=p
  · rw [tape,dif_pos signal]
    exact (at_ root rep g signal.choose).symm.trans (congrArg (cell root rep g) signal.choose_spec)
  · rw [tape,dif_neg signal];exact (fixed_outside root rep g p signal).symm

def initial (start:ℤ)(q:Bits b)(g:Data n):Config b (Option Bool):=⟨⟨start,cell root rep g⟩,q⟩
theorem model (start:ℤ)(q:Bits b)(g:Data n):
    config (loc root rep) (cell root rep (fun _=>true)) (fun _=>some) start q g=initial root rep start q g:=by
  unfold config initial;rw [tape_eq]

variable (start:ℤ)(q:Bits b)(M:Machine b (Option Bool))
    (run:(g:Data n)→Execution M (initial root rep start q g))
    (correct:∀g,(run g).answer=true↔0<CopyCuts.countCNF root (CopyCuts.expand rep g))

private theorem cast_execution {Γ:Type}{δ:Machine b Γ}{c d:Config b Γ}(h:c=d)(r:Execution δ d):
    let e:Execution δ c:=h.symm ▸ r
    e.answer=r.answer ∧ e.steps=r.steps:=by cases h;exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1200000 in
include correct in
theorem original (large:4096≤n+1):
    ((n+1:ℕ):ℚ)^3≤208*(b+1:ℕ)*MainAverage.mean (fun c:TourSampling.Cycle n=>((run (adjacency c)).steps:ℚ)) ∧
    ∃c:TourSampling.Cycle n,CopyCuts.countCNF root (CopyCuts.expand rep (adjacency c))=1 ∧
      (n+1)^3≤208*(b+1)*(run (adjacency c)).steps:=by
  let e(g:Data n):Execution M (config (loc root rep) (cell root rep (fun _=>true)) (fun _=>some) start q g):=
    (model root rep start q g).symm ▸ run g
  have same(g:Data n):(e g).answer=(run g).answer ∧ (e g).steps=(run g).steps:=cast_execution (model root rep start q g) (run g)
  have ok(g:Data n):(e g).answer=true ↔ 0<CopyCuts.countCNF root (CopyCuts.expand rep g):=by rw [(same g).1];exact correct g
  have a:=TapeInput.original (loc root rep) (cell root rep (fun _=>true)) (fun _=>some) start q M e root rep ok large
  obtain ⟨c,one,time⟩:=TapeInput.worst_positive (loc root rep) (cell root rep (fun _=>true)) (fun _=>some) start q M e root rep ok large
  simp only [fun g=>(same g).2] at a time
  exact ⟨a,c,one,time⟩

#print axioms fixed_outside
#print axioms tape_eq
#print axioms original
end
end Paper7.PermissionFileTape
