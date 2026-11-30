import Paper7.DegreeThreePlaneOuterAssignment
import Paper7.DegreeThreePlaneOuterLocalRoutes

/-! Every source occurrence attaches to the active variable block in
chronological order. Consecutive occurrences of one variable meet at
one actual shared seam. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
open Mesh Mesh.Outer
open scoped Classical
variable {n m:ℕ} (T:ExactTable n m) (live:T.Live)
abbrev Way (a b:Name T):=Corridor.Path (Adj T) (temp T) a b

private theorem inlet (i:Fin (3*m)):Adj T (lvar T i (if decide (first T i) then 1 else 4)) (lvar T i 6):=⟨.var i 3,rfl,rfl⟩
private theorem into (i:Fin (3*m)):Adj T (lvar T i 6) (aHalf T i 3):=⟨.var i 4,rfl,rfl⟩
private theorem leaving (i:Fin (3*m)):Adj T (aHalf T i 0) (lvar T i 7):=⟨.var i 5,rfl,rfl⟩
private theorem outlet (i:Fin (3*m)):Adj T (lvar T i 7) (lvar T i (if decide (last_ T i) then 2 else 5)):=⟨.var i 6,rfl,rfl⟩

def variable_enter (i:Fin (3*m)) (h:first T i):Way T (assign T live (.base (Base.variable_ (owner T i) 0))) (assign T live (.half false i 3)):=by
  have b:=inlet T i;rw [decide_eq_true h] at b
  have t:top T live (owner T i)=i:=(starts T live i).mp h
  change Way T (.left (.cell (top T live (owner T i)) 0)) (aHalf T i 3)
  rw [t];exact (Corridor.Path.one b).append (Corridor.Path.one (into T i)) trivial

def variable_leave (i:Fin (3*m)) (h:last_ T i):Way T (assign T live (.half false i 0)) (assign T live (.base (Base.variable_ (owner T i) 1))):=by
  have b:=outlet T i;rw [decide_eq_true h] at b
  have t:bottom T live (owner T i)=i:=(ends T live i).mp h
  change Way T (aHalf T i 0) (.left (.cell (bottom T live (owner T i)) 1))
  rw [t];exact (Corridor.Path.one (leaving T i)).append (Corridor.Path.one b) trivial

theorem join_rows {i j:Fin (3*m)} (adj:i.val+1=j.val):i.rev.castSucc=j.rev.succ:=by
  apply Fin.ext;change (3*m-(i.val+1))=(3*m-(j.val+1))+1
  have h:=j.isLt;omega

def variable_next (i j:Fin (3*m)) (adj:i.val+1=j.val) (same:owner T i=owner T j):Way T (assign T live (.half false i 0)) (assign T live (.half false j 3)):=by
  have lt_:i<j:=by change i.val<j.val;omega
  have hl:¬last_ T i:=fun last=>last j lt_ same
  have hf:¬first T j:=fun start_=>start_ i lt_ same
  have s:=outlet T i;rw [decide_eq_false hl] at s
  have d:=inlet T j;rw [decide_eq_false hf] at d
  change Adj T (lvar T i 7) (lvar T i 5) at s
  change Adj T (lvar T j 4) (lvar T j 6) at d
  have seam:lvar T i 5=lvar T j 4:=congrArg (fun k=>Atom.left (Left.join k true)) (join_rows adj)
  have tail:= (Corridor.Path.one d).append (Corridor.Path.one (into T j)) (show temp T (lvar T j 6) from trivial)
  rw [←seam] at tail
  have middle:Way T (lvar T i 7) (aHalf T j 3):=(Corridor.Path.one s).append tail trivial
  exact (Corridor.Path.one (leaving T i)).append middle trivial

theorem left_flank (i:Fin (3*m)) (j:Fin 3):Adj T (aHalf T i (halfArc false j).1) (aHalf T i (halfArc false j).2):=by
  fin_cases j
  · exact ⟨.var i 7,rfl,rfl⟩
  · exact ⟨.var i 8,rfl,rfl⟩
  · exact ⟨.var i 9,rfl,rfl⟩

theorem left_rail (i:Fin (3*m)) (r:Fin 4):
    let ends:=dir r (Site.half false i r) (Site.pin 0 i.rev r)
    Adj T (assign T live ends.1) (assign T live ends.2):=by
  fin_cases r
  · exact ⟨.var i 10,rfl,rfl⟩
  · exact ⟨.var i 11,rfl,rfl⟩
  · exact ⟨.var i 12,rfl,rfl⟩
  · exact ⟨.var i 13,rfl,rfl⟩
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.variable_next
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.left_rail
