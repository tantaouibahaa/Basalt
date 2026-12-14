/-! `open` variants, `export`, command-level `in`, and macro/syntax commands
kept as opaque token runs. -/

namespace Foo
def bar : Nat := 1
def baz : Nat := 2
end Foo

open Foo (bar baz)
open Foo hiding baz
open Foo renaming bar → fooBar, baz → fooBaz
open scoped Foo
open Foo Nat

export Foo (bar)

open Foo in
def usesBar : Nat := bar + 1

set_option pp.all true in
open Foo in
theorem usesBaz : baz = 2 := by
  rfl

/-- A doubling notation. -/
syntax "⊞" term:max : term

macro_rules
  | `(⊞ $x) => `($x + $x)

local macro "twice " t:tactic : tactic => `(tactic| ($t; $t))

declare_syntax_cat myCat

syntax:65 term " +++ " term:66 : term

macro_rules | `($a +++ $b) => `($a ++ $b ++ $b)

elab "myElab" : term => return default

elab_rules : tactic
  | `(tactic| myElab) => pure ()

def afterMacros : Nat := 3
