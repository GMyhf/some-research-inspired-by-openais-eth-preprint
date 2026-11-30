import Paper7.DNNFOriginalReadBits

/-! Decode the original tree and signed CNF with a single unary input-length
scan, explicit token tests, word range comparators, list construction and
recursive tree assembly. The bound is on the actual source bit string. -/
namespace Paper7.DNNF.OrdinarySource.ReadBits
open BitStream WordSimulation OrdinaryFile.Writer DefinitionalCNF

theorem Good.mono {r : Reader α} {c : Codec α} {x : α} {p q : ℕ}
    (h : Good r c x p) (le : p≤q) : Good r c x q :=
  fun tail => ⟨(h tail).1,(h tail).2.trans le⟩

theorem good_name (m : ℕ) (x : Fin m) : Good (readName m) (address m) x (10*((address m).size x+1)) := by
  intro tail
  exact ⟨(name_put m x tail).1,(name_put m x tail).2.trans (by change _≤10*(addressWidth m+1); omega)⟩

def token (m fuel : ℕ) : Reader (Shape.Token (Fin m))
  | [] => ⟨none,1⟩
  | false::xs => ⟨some (.inl (),xs),1⟩
  | true::xs => (series (readName m) fuel xs).map (fun (labels,tail) => (.inr labels,tail)) 2

def tokenLabels {V : Type} : Shape.Token V → ℕ
  | .inl _ => 0 | .inr xs => xs.length

theorem good_token (m fuel : ℕ) (t : Shape.Token (Fin m)) (enough : tokenLabels t≤fuel) :
    Good (token m fuel) (Shape.tokenCodec (address m)) t
      (14*((Shape.tokenCodec (address m)).size t+1)) := by
  rcases t with ⟨⟩ | labels
  · intro tail
    exact ⟨rfl,by change 1≤14*(1+1); decide⟩
  · have H := good_series (readName m) (address m) labels fuel 10 enough (fun x _ => good_name m x)
    intro tail
    obtain ⟨out,price⟩ := H tail
    change (series (readName m) fuel ((sequence (address m)).put labels tail)).out = _ at out
    change _ ∧ _≤14*(listSize (address m) labels+1+1)
    simp only [Shape.tokenCodec,Codec.either,token,Result.map,out,Option.map_some]
    exact ⟨trivial,by omega⟩

def loadTree : ℕ → List (Shape.Token V) → Result (Shape V × List (Shape.Token V))
  | 0,_ | _+1,[] => ⟨none,1⟩
  | _+1,.inr b::rest => ⟨some (.bag b,rest),1⟩
  | fuel+1,.inl _::rest =>
    (loadTree fuel rest).bind (fun (p,more) =>
      (loadTree fuel more).map (fun (q,tail) => (.attach p q,tail)) 3)

theorem loadTree_put (s : Shape V) (tail : List (Shape.Token V)) (fuel : ℕ) (enough : s.tokens.length≤fuel) :
    (loadTree fuel (s.tokens++tail)).out = some (s,tail) ∧ (loadTree fuel (s.tokens++tail)).work≤3*s.tokens.length := by
  induction s generalizing tail fuel with
  | bag b =>
    cases fuel with
    | zero => simp [Shape.tokens] at enough
    | succ => exact ⟨rfl,by change 1≤3*1; decide⟩
  | attach p q hp hq =>
    cases fuel with
    | zero => simp [Shape.tokens] at enough
    | succ fuel =>
      simp only [Shape.tokens,List.length_cons,List.length_append] at enough
      obtain ⟨pr,pc⟩ := hp (q.tokens++tail) fuel (by omega)
      obtain ⟨qr,qc⟩ := hq tail fuel (by omega)
      simp only [Shape.tokens,List.cons_append,List.append_assoc,loadTree,Result.bind,pr,Result.map,
        qr,Option.map_some,List.length_cons,List.length_append]
      exact ⟨trivial,by omega⟩

def literalReader (m : ℕ) := readPair (readName m) flag

theorem good_literal (m : ℕ) (x : Literal (Fin m)) :
    Good (literalReader m) ((address m).pair Codec.flag) x (10*(((address m).pair Codec.flag).size x+1)) := by
  obtain ⟨x,b⟩ := x
  have H := good_pair (readName m) flag (address m) Codec.flag x b _ 1 (good_name m x)
    (fun _ => ⟨rfl,le_rfl⟩)
  exact H.mono (by change 10*(addressWidth m+1)+1+1≤10*(addressWidth m+1+1); omega)

theorem size_member (c : Codec α) (xs : List α) (x : α) (h : x∈xs) : c.size x≤listSize c xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · simp only [listSize]
      omega
    · have H := ih tail
      simp only [listSize]
      omega

def formulaReader (m fuel : ℕ) := series (series (literalReader m) fuel) fuel

theorem good_formula (m fuel : ℕ) (F : CNF (Fin m)) (fit : (formula (address m)).size F≤fuel) :
    Good (formulaReader m fuel) (formula (address m)) F (14*(formula (address m)).size F) := by
  let lit := (address m).pair Codec.flag
  let row := sequence lit
  have nrow : F.length≤fuel := (list_height row F).le.trans fit
  apply good_series _ row _ _ 12 nrow
  intro l hl
  have atrow : row.size l≤fuel := (size_member row F l hl).trans fit
  have nlit : l.length≤fuel := (list_height lit l).le.trans atrow
  exact (good_series _ lit l fuel 10 nlit (fun x _ => good_literal m x)).mono (by change 12*listSize lit l ≤12*(listSize lit l+1); omega)

def shapeReader (m fuel : ℕ) : Reader (Shape (Fin m)) := fun tape =>
  (series (token m fuel) fuel tape).bind (fun (tokens,rest) =>
    (loadTree fuel tokens).bind (fun (s,extra) =>
      if extra.isEmpty then ⟨some (s,rest),1⟩ else ⟨none,1⟩))

theorem good_shape (m fuel : ℕ) (s : Shape (Fin m)) (fit : (Shape.codec (address m)).size s≤fuel) :
    Good (shapeReader m fuel) (Shape.codec (address m)) s (20*(Shape.codec (address m)).size s+1) := by
  let c := Shape.tokenCodec (address m)
  have count := list_height c s.tokens
  have enough : s.tokens.length≤fuel := count.le.trans fit
  have labels (t : Shape.Token (Fin m)) : tokenLabels t≤c.size t := by
    cases t with
    | inl => exact Nat.zero_le _
    | inr xs =>
      change xs.length ≤ listSize (address m) xs+1
      have := list_height (address m) xs
      omega
  have H := good_series (token m fuel) c s.tokens fuel 14 enough
    (fun t ht => good_token m fuel t ((labels t).trans ((size_member c s.tokens t ht).trans fit)))
  intro tail
  obtain ⟨out,price⟩ := H tail
  obtain ⟨tree,work⟩ := loadTree_put s [] fuel enough
  rw [List.append_nil] at tree work
  change (shapeReader m fuel ((sequence c).put s.tokens tail)).out = _ ∧
    (shapeReader m fuel ((sequence c).put s.tokens tail)).work ≤ 20*listSize c s.tokens+1
  simp only [shapeReader,Result.bind,out,tree,List.isEmpty_nil,if_true]
  exact ⟨trivial,by omega⟩

def measure : Tape→ℕ×ℕ
 | [] => (0,0)
 | _::xs => let t := measure xs; (t.1+1,t.2+2)

theorem measure_eq (xs : Tape) : measure xs = (xs.length,2*xs.length) := by
  induction xs with | nil => rfl | cons b xs ih => simp [measure,ih,Nat.mul_succ]

def source (m : ℕ) : Reader (Shape (Fin m) × CNF (Fin m)) := fun tape =>
  let len := measure tape
  let parsed := readPair (shapeReader m len.1) (formulaReader m len.1) tape
  ⟨parsed.out,len.2+parsed.work⟩

theorem source_put (m : ℕ) (s : Shape (Fin m)) (F : CNF (Fin m)) (tail : Tape) :
    let c := sourceCodec (address m)
    let tape := c.put (s,F) tail
    (source m tape).out=some ((s,F),tail) ∧ (source m tape).work≤2*tape.length+20*c.size (s,F)+2 := by
  let c := sourceCodec (address m)
  let tape := c.put (s,F) tail
  let sizeS := (Shape.codec (address m)).size s
  let sizeF := (formula (address m)).size F
  have length_ := c.length_put (s,F) tail
  change tape.length = sizeS + sizeF + tail.length at length_
  have hs := good_shape m tape.length s (by change sizeS≤_; omega)
  have hf := good_formula m tape.length F (by change sizeF≤_; omega)
  obtain ⟨eq,bound⟩ := good_pair _ _ _ _ _ _ _ _ hs hf tail
  change (readPair _ _ tape).out = _ at eq
  change (readPair _ _ tape).work ≤ 20*sizeS+1+14*sizeF+1 at bound
  change (source m tape).out = _ ∧ (source m tape).work≤2*tape.length+20*(sizeS+sizeF)+2
  simp only [source,measure_eq]
  exact ⟨eq,by omega⟩

end Paper7.DNNF.OrdinarySource.ReadBits
#print axioms Paper7.DNNF.OrdinarySource.ReadBits.loadTree_put
#print axioms Paper7.DNNF.OrdinarySource.ReadBits.source_put
