def greeting : String := "Hello, world!"

def escapes : String := "quote: \" backslash: \\ newline: \n tab: \t unicode: λ hex: \x41"

def unicodeLit : String := "αβγ → ∀∃ ⟨⟩"

def charList : List Char := ['x', '\\', '\t', '"', '\x41', 'λ']

def emptyStr : String := ""

def multiLine : String := "line one
line two"

#eval greeting.length
#eval s!"interpolated {greeting}"
#check 'a'.toNat
